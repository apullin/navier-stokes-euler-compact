import NavierStokes.ActualCoreSupport

/-!
# Actual cycle preservation

Wave regularity, particular-stage controls, cycle parameters and periodicity, physical prefixes,
state coherence, mean potentials and physical data, signed and particular coherence and
dynamics, Gaussian bounds, and the run invariant preserved by every correction cycle.
-/

open NavierStokes.PhysicalCurlCovariance
  (cartesianDomain cartesianDomain_open polarCoordinates_back polarCoordinates_valid)

open NavierStokes.ActualPrimaryBounds (fullCopy fullCopy_smooth fullStrip)
open NavierStokes.CorrectionInitialization.ActualPrimary (signedPhase standardStrip preparedFor preparedDomain signedCoefficients)
open NavierStokes.HarmonicWaveInteraction (zeroSection smooth_zeroSection)
open NavierStokes.PressureStream (torusPoint)
open NavierStokes.PhysicalParticularWave (slowProjection torusReadout)
attribute [local simp] Prod.slowPair Prod.torusCoord
open scoped BigOperators ContDiff Topology ComplexConjugate InnerProductSpace

noncomputable section
namespace NavierStokes
open CommonCoverSolve CommonCoverClass CommonCoverTransport VariableGaugeMean CorrectionInitialization.CommonWindow LabelSupportPreservation SimilarityCoordinates GaussianTailFlat ActualGaussianCoverage LinearWaveBounds Filter Function Set WeightedClasses ActualPrimaryCoherence BaseChartJets ChartScales CorrectionInitialization CorrectionState CorrectionStep ErrorHarmonics HarmonicResidual HarmonicWaveInteraction ParticularWaveAssembly ParticularWaveBounds PeriodizedWaveBounds PhysicalMeanDomain TorusAverages WaveEdgeExtension
-- === NavierStokes.ActualWaveRegularity ===
namespace ActualWaveRegularity
open LabelSumBounds Complex Finset SignedWaveUpdate WaveStateRegularity LocalSignedRequest
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {z : D} (a : CopyData D I)
open CopyData LinearWaveBounds.WaveCoefficients in
theorem common_amplitude_translation {Ω n} {e : I ≃ I} (hpsi : ∀ i x, x ∈ Ω → a.cutoff n (e i) (x + z) = a.cutoff n i x) (ha : ∀ i x, x ∈ Ω → a.amplitude n (e i) (x + z) = a.amplitude n i x) :
    TranslationOn Ω z $ a.common.amplitude n :=
  .tsum_reindex e $ by simp_all [localized, withCutoff, raw]
open TranslationOn in
theorem commonCorrected_translation (a : CopyData D I) s d {Ω} (hOm : IsOpen Ω) n (hR : TranslationOn Ω z $ a.radius n) (hr : TranslationOn Ω z $ d.radialField n) (hPhiq : TranslationOn Ω z $ a.background.phase n) (ha : TranslationOn Ω z $ a.common.amplitude n) :
    TranslationOn Ω z $ (a.commonCorrected s d).amplitude n := realizedCoefficient_translation hOm _ hR hr (const _) (const _) hPhiq ha
section
variable {coord} (U : SlowRegion coord)
def fullDomain : Set WavePoint :=
  liftDomain $ slowDomain U.carrier
theorem fullDomain_open :
    IsOpen $ fullDomain U :=
  liftDomain_open (slowDomain_open U.isOpen)
end
theorem finite_regular {ι : Type} {coord a b} {U : SlowRegion coord} labels (u : ι → Oscillation MeanPoint)
    (h : ∀ l, AngularSmooth (slowDomain U.carrier) (u l) ∧
      OscillationPeriodic U.carrier (u l) ∧ WaveSupport U a b (u l)) :
    AngularSmooth (slowDomain U.carrier) (fieldSum labels u) ∧
    OscillationPeriodic U.carrier (fieldSum labels u) ∧
    WaveSupport U a b (fieldSum labels u) :=
  ⟨fun n i ↦ .sum fun l _ ↦ (h l).1 n i,
    fun n R t ht θ Y _ ↦ by ext; simp [fieldSum, (h _).2.1 n R t ht θ Y],
    fun n θ i x hx hn ↦ (exists_ne_zero_of_sum_ne_zero hn).elim fun l h' ↦ (h l).2.2 n θ i x hx h'.2⟩
theorem signed_amplitude_deck (p : PeriodizedSignedParameters MeanPoint I) s
    (request : ℕ → WavePoint → Vec2) n i j x z
    (hH : p.matrix j n (x + z) = p.matrix i n x)
    (hT : p.target j n (x + z) = p.target i n x)
    (hR : request n (x + z) = request n x)
    (hm : p.mask j n (x + z) = p.mask i n x)
    (hv : p.fundamental j n (x + z) = p.fundamental i n x) :
    (p.copyData s request).amplitude n j (x + z) = (p.copyData s request).amplitude n i x := by
  unfold PeriodizedSignedParameters.copyData coefficients homogeneousCoefficients signedVector signedScalar
  simp_all
end ActualWaveRegularity
-- === NavierStokes.ActualParticularStageControls ===
namespace ActualParticularStageControls
open TorusInverse ActualCarrierGeometry ActualParticularControl BaseContextAssembly LocalizedWaveBounds PhysicalParticularWave PrimaryGeometryAssembly WaveEnvelopeTransport ActualCarrierTransportBase ActualCoreSupport LabelSumBounds Real ScaledActualParticularControl SlotColoring ParticularParameters ModalCopy CurlClassBounds CorrectionInitialization.ActualPrimary Geometry PrimaryTargetBounds WeightedJets HarmonicSourceSupport
open ActualSignedGeometry hiding vectors_det
open ActualPrimaryBounds hiding spatialLabel
abbrev Label B N0 := ActualInitialization.Index B N0
variable {B N0} (x : ActualCycleState B N0)
section
variable (l : Label B N0)
def referenceFrame :=
  (signedPhase l).frame l.1
def background : WaveCoefficients WavePoint :=
  signedCoefficients l
open ActualInitialization in
theorem carrier_phase {b} j
    (hl : SameCarrier b $ tangentBlock l) :
    (readoutCarrier (background l) b j).phase =
      (background l).phase := by
  funext n z
  unfold readoutCarrier fullPhase
  simp [← hl.phase, ← hl.angular, ← hl.frequency]
  have hk : (tangentBlock l).frequency n ≠ 0 := (chartCoefficients_frequency_pos l.2 l.1 n).ne'
  field_simp
  rw [mul_comm]
  exact (InitialBlocks.phase_split ..).symm
variable (B) in
def directions : GraphDirections WavePoint :=
  PrimaryResidualClass.directions $ commonContext B
def currentResidual :=
  residualBlock (commonContext B) x.state (x.blocks l) (x.gaussian l) 0
def canonicalParameters : ParticularParameters where
  frame n := transportedFrame (referenceFrame l)
    (nativeParameter l.1 n)
    (clockWeight h (Q n) (Q (cellBand l.1)))
    (normalWeight (Q n) (Q (cellBand l.1)) (carrier h n) (carrier h (cellBand l.1)))
  geometry := ActualCarrierTransportBase.geometry l
  length n := referenceLength l / clock l n
  cutoff := cutoff l
  background := background l
  directions := directions B
def slowStrip : StripData SlowPoint :=
  standardStrip.pullback PressureStream.parameterInclusion
variable (n k)
def controlConstruction :=
  constructSelected (preparedFor B N0) slots.radius_pos
    (fun i : Label B N0 × ℕ ↦ i.1.1) (·.1.2)
def controlClock B N0 :=
  clockScale id (fun l : Label B N0 ↦ fun _ ↦ cellBand l.1)
    (fun _ _ ↦ near_distance) h
def controlNormal :=
  let window (l : Label B N0) n : near l n → _ := near_distance
  have hh := outgoing.h_nonneg
  let N := normalScale window hh
  { N with
    value (l : Label B N0) n := normalWeight (Q n) (Q (cellBand l.1)) (carrier h n) (carrier h (cellBand l.1))
    value_pos l n := normalScale_value window hh l n ▸ N.value_pos l n
    bounds l n ha := normalScale_value window hh l n ▸ N.bounds l n ha }
abbrev controlPhi (i : Label B N0 × ℕ) :=
  nativeParameter i.1.1 i.2
def controlNeighborhood : Set MeanPoint :=
  {z | z.1 ∈ slowStrip.domain ∧
    nativeParameter l.1 n z.1 ∈
      (preparedDomain B N0).carrier l.1 ∧
    (((canonicalParameters l).geometry n).coordinates k z.2).2 ∈
      Ioo 0 ((canonicalParameters l).length n)}
def meanPatch : Set MeanPoint :=
  {z | near l n ∧ z ∈ controlNeighborhood l n k ∧
    (((canonicalParameters l).geometry n).coordinates k z.2).1 ∈ Icc (-slots.radius) slots.radius}
abbrev controlPatch : Set WavePoint :=
  meanProjection ⁻¹' meanPatch l n k
theorem control_scale_le (i : Label B N0 × ℕ) (ha : near i.1 i.2) :
    S (cellBand i.1.1) ≤ 25 * slowStrip.slow i.2 :=
  (S_window_le ha.1 (near_distance ha).2).trans
    (by gcongr; apply le_max_right)
theorem control_reference_separated :
    Separated (referenceGeometry l) slots.radius $ controlConstruction.L (l,n) :=
  (clockWindow_injective _ _).mono $ image_mono (clockWindow l.1).core_subset_outer
abbrev gapBudget := CommonWindow.gap h + nativeGap h
theorem control_geometry_bound (ha : near l n) :
    argumentCost (geometry l n) ≤
      slotCost vectors_det (controlClock B N0) gapBudget * slowStrip.slow n ^ 2 :=
  slot_geometry_cost slots vectors_det (fun l _ ↦ spatialLabel l)
    slowStrip outgoing.h_nonneg (controlClock B N0) gap gapBudget
    (fun l x ha ↦ (near_distance ha).elim fun h1 h2 ↦ by
      unfold ActualCarrierTransportBase.gap
      grind [nativeIndex_gap (m := cellBand l.1) h outgoing.h_nonneg ha.1 (Nat.one_le_of_lt $ label_large l) h1 h2,
        (indexBounds h outgoing.h_nonneg).gap_le x])
    (fun l _ ↦ label_large l)
    (control_scale_le ⟨·, ·⟩) l n ha
theorem groupedEnvelope_eq :
    groupedEnvelope ActualCarrierTransportBase.geometry (fun _ _ ↦ slots.radius)
      (length controlConstruction $ controlClock B N0)
      (envelope controlConstruction $ controlClock B N0) =
      ActualPrimaryBounds.envelope := by
  funext l n z
  show copyEnvelope _ _ (referenceLength l / clock l n) (pulseEnvelope l $ clock l n * ·) z.2 = _
  unfold ActualPrimaryBounds.envelope copyEnvelope rectangle
  simp [← coordinates_clock l n, nativeTimeMap, Prod.le_def, le_div_iff₀', clock_pos, referenceLength]
theorem control_envelope_bound {l : Label B N0} {n k z} (hz : z ∈ controlPatch l n k) :
    fullEnvelope l n z ≤ exp (-
      (gaussianRate (preparedFor B N0).M⁻¹ (preparedFor B N0).u /
        (controlClock B N0).upper) *
      (((ActualCarrierTransportBase.geometry l n).coordinates k (meanProjection z).2).2 /
        (referenceLength l / clock l n) - 1 / 2)^2 * (referenceLength l / clock l n)) := by
  have hv := Ioo_subset_Icc_self hz.2.1.2.2
  refine ((congr_fun₃ groupedEnvelope_eq l n _).symm.trans $ copyEnvelope_eq_copy (separated_transport (control_reference_separated l n)
      (clock_pos l n) $ gap l n) _ ⟨hz.2.2, hv⟩).trans_le ?_
  have hb := envelope_uniform_bound controlConstruction (controlClock B N0) (preparedFor B N0).u_pos
    (fun l _ ↦ prepared_lambda_lower _ slots.radius_pos l.2 l.1) (fun _ _ ↦ rfl)
    l n hz.1 hv
  rwa [theta_eq, show (controlClock B N0).lower = _ from one_div _] at hb
def data l j :=
  (canonicalParameters l).copyData (currentResidual x l) j
abbrev copySource j l :=
  blockSource (currentResidual x l) j
abbrev currentSource j l := (data x l j).source
/-- Source jets in the same mean coordinates used by the copy solver. -/
abbrev CopySourceClass j α :=
  UniformWaveClass standardStrip envelope α (copySource x j)

variable {α}
theorem current_source_class 
    (H : UniformHarmonicInteraction.UniformVelocity
      standardStrip envelope α (currentResidual x))
    j (hj : j ≠ 0) : CopySourceClass x j α := pi (H · j hj)
theorem actual_modal_control j (hj : j ≠ 0)
    (H : CopySourceClass x j α)
    (part : LinR ComplexVector Space) :
    let d l n := (canonicalParameters l).frame n
    (∀ l n, near l n → ∀ k, ModalInputs (d l n) j (part ∘ copySource x j l n)
      (ActualCarrierTransportBase.geometry l n) k (controlNeighborhood l n k)
      (referenceLength l / clock l n)) ∧
    UniformLocalJets standardStrip
      (fun l n ↦ standardStrip.waveWeight (envelope l n))
      α meanPatch (fun l n k ↦ modalCopy (d l n) j (part ∘ copySource x j l n)
        (ActualCarrierTransportBase.geometry l n) k) := by
  have hf : UniformWaveClass standardStrip envelope α
      (fun l n ↦ part ∘ copySource x j l n) := clm H part
  exact groupedEnvelope_eq ▸ scaledControl slowStrip controlConstruction
    (.id ℝ _) controlPhi (controlClock B N0) controlNormal
    _ gap _
    (slowChangeCost_one h) (by norm_num)
    (slotCost_one vectors_det _ gapBudget)
    (fun _ ha ↦ (near_distance ha).elim $ norm_slowChange_le h)
    control_scale_le (fun l n _ ↦ control_reference_separated l n)
    control_geometry_bound j hj _ (groupedEnvelope_eq ▸ hf)
theorem raw_jets
    j (hj : j ≠ 0)
    (H : CopySourceClass x j α) :
    UniformLocalJets
      fullStrip
      (fun l n ↦ fullStrip.waveWeight (fullEnvelope l n))
      α controlPatch (fun l ↦ (data x l j).amplitude) ∧
    UniformLocalJets
      fullStrip
      (fun l n ↦ fullStrip.waveWeight (fullEnvelope l n))
      (α+1/2) controlPatch (fun l ↦ (data x l j).pressure) := by
  have amp part :=
    (actual_modal_control x j hj H part).2
  obtain ⟨g1, g2, g3⟩ := native_geometry_jets slowStrip controlConstruction (.id ℝ _) controlPhi (controlClock B N0)
    _ _ (fun _ _ ↦ slots.radius) (slowChangeCost_one h) (by norm_num)
    (slotCost_one vectors_det _ gapBudget)
    (fun _ ha ↦ (near_distance ha).elim $ norm_slowChange_le h)
    control_scale_le control_geometry_bound
  have pressure part :=
    projectedPressure g1 g2 g3
      (amp part) ((H.restrict_patch $ Prod.map id Prod.fst).clm part) ((harmonic_inverse_bandBound standardStrip _ fun _ ↦ hj).jets _ _)
      (mul_pos controlNormal.lower_pos controlConstruction.b_pos)
      fun i z hz ↦ frame_normal_lower _ _ _ _ _ _ _ (fun _ _ ↦ slots.radius) hz.2
  have hp := (pressure realPart).add $ (pressure imagPart).clm $ .mul ℝ ℂ Complex.I
  simp only [one_mul, ← neg_add_rev, mul_comm $ carrierFrequency standardStrip _] at hp
  exact ⟨(((amp realPart).clm complexify).add $ ((amp imagPart).clm complexify).clm $ complexScale Complex.I).precomp_linear meanProjection, hp.precomp_linear meanProjection⟩
def carrierCells : Cells WavePoint Frequency :=
  scalarCells meanProjection
    (ActualCarrierTransportBase.geometry $ l) (fun _ ↦ slots.radius)
    (fun _ ↦ referenceLength $ l)
    (clock $ l)
    $ geometry_outer_injective $ l
theorem data_cutoff_support j
    n k :
    support ((data x l j).cutoff n k) ⊆ (carrierCells l).carrier n k := fun _ hz ↦ by
  have := (referenceWindow slots.radius_pos $ referenceLength_pos l).cutoff_support (left_ne_zero_of_mul hz)
  change _ ∧ _ at this ⊢
  simp_all [nativeTimeMap, referenceWindow, div_le_iff₀, le_div_iff₀, clock_pos, mul_comm]
  exact this
def refinedSlowCore n :=
  activeSlowCore l n ∩ {p |
    radialRatio (torusPoint p 0) ∈
      Icc (leftRadius nominal)
        (rightRadius nominal) ∧
    nativeQ l n (torusPoint p 0) ∈ Icc (1/2 : ℝ) 2}
abbrev refinedSourceRegion n :=
  sourceRegion (refinedSlowCore l n)
    (ActualCarrierTransportBase.geometry l n) slots.radius (referenceLength l) (clock l n)
end

theorem refined_carrier_factorization (hN : geometricThreshold ≤ N0)
    (l : Label B N0) n {z : MeanPoint} (hp : z.1 ∈ parameterDomain) :
    torusPoint z.1 z.2 ∈ refinedCarrier l n ↔ z ∈ refinedSourceRegion l n := by
  by_cases hn : ActualCarrierTransportBase.Ordered l n <;> simp [mem_refinedCarrier_iff l n hp.1, refinedSlowCore, activeSlowCore, hn, ActualGaussianCoverage.sourceRegion]
  · simp [HarmonicSourceSupport.nativeUnion, PeriodizedWaveBounds.nativeCell, nativeSlow_toAbsolute_eq_slowChange, mem_sourceCell_clock (clock_pos l n), ← (chartGeometry_coordinates n _ _ hn _ z.2).trans (coordinates_clock l n _ z.2).symm, labelCarrier, actualSourceCore, -timeLinear_apply]
    exact and_right_comm
  · exact fun hc ↦ absurd (index_le (labelCarrier_near hN hp.1 hp.2 hc).2) hn
abbrev InputSupport : Prop :=
  ∀ l, InputSupportOn ActualInitialization.geometry.domain
    (refinedCarrier l)
    (x.blocks l) (x.gaussian l) $ 0
section
variable (hN : geometricThreshold ≤ N0) (l : Label B N0)
  (hs : InputSupportOn ActualInitialization.geometry.domain
    (refinedCarrier l) (x.blocks l) (x.gaussian l) 0) (j n) {z : WavePoint}
include hN hs
theorem copySource_zero_germ {z : MeanPoint} (hz : z.1 ∈ parameterDomain)
    (hn : z ∉ refinedSourceRegion l n) : GermEq z (copySource x j l n) 0 :=
  residualSource_zero_germ_on (commonContext B) x.state
    ActualInitialization.geometry.domain_open
    (refinedCarrier_closed l) hs j hz
    (hn ∘ (refined_carrier_factorization hN l n hz).mp)

theorem currentSource_zero_germ z (hz : slowProjection z ∈ parameterDomain)
    (hn : meanProjection z ∉ refinedSourceRegion l n) :
    GermEq z (currentSource x j l n) 0 :=
  (copySource_zero_germ x hN l hs j n hz hn).comp_tendsto
    meanProjection.continuous.continuousAt

theorem exterior_copy_germs {k}
    (hz : slowProjection z ∈ parameterDomain) (hk : z ∈ (carrierCells l).carrier n k)
    (hn : meanProjection z ∉ refinedSourceRegion l n) :
    let a := data x l j
    GermEq z (a.cutoff n k) 0 ∨ GermEq z (a.amplitude n k) 0 ∧ GermEq z (a.pressure n k) 0 := by
  have hcn := clock_pos l n
  have hLn := referenceLength_pos l
  let t (y : WavePoint) := ((geometry l n).coordinates k (meanProjection y).2).2
  let len := referenceLength l / clock l n
  have : Continuous t := (coordinates_contDiff _ k).continuous.snd.comp (by fun_prop)
  by_cases ht : t z ∈ Icc (len / 6) (5 * len / 6)
  · refine .inr $ eventually_and.mp ?_
    filter_upwards [meanProjection.continuous.continuousAt $ show ∀ᶠ y in 𝓝 $ meanProjection z, ∀ v ∈ Icc 0 len, copySource x j l n (sourceArgument (geometry l n) k (y, v)) = 0 by
        refine isCompact_Icc.eventually_forall_of_forall_eventually fun v hv ↦ (copySource_zero_germ x hN l hs j n ‹_› fun hh ↦ ?_).comp_tendsto
          (sourceArgument_smooth _ _).continuous.continuousAt
        cases mem_iUnion.mp hh.2
        rename_i hi
        cases native_copy_unique (geometry_outer_injective l n) (sourceCell_subset_outer slots.radius_pos hLn hcn hi) $ by
          have := padding_pos slots.radius_pos hLn
          erw [coordinates_path]
          exact ⟨hk.1, Icc_subset_Icc (div_nonpos_of_nonpos_of_nonneg (by linarith) hcn.le) (div_le_div_of_nonneg_right (by linarith) hcn.le) hv⟩
        exact hn ⟨hh.1, mem_iUnion_of_mem _ ⟨by simpa [sourceArgument, coordinates_path] using hi.1, ht⟩⟩,
      this.continuousAt $ isOpen_Ioo.mem_nhds $ show t z ∈ Ioo 0 len from Icc_subset_Ioo (by positivity) (by linarith [div_pos hLn hcn]) ht] with y hy ⟨h3, h4⟩
    exact (complexCopy_zero_of_path _ _ _ _ _ (meanProjection y) fun u ⟨h1, h2⟩ ↦
        hy _ ⟨by nlinarith, by nlinarith⟩).imp_right (· _)
  exact .inl $ ((profile_eventually_zero $ by
    contrapose! ht
    constructor
    all_goals nlinarith [abs_le.mp ht, div_mul_cancel₀ (clock l n * t z) hLn.ne', div_mul_cancel₀ (referenceLength l) hcn.ne']).comp_tendsto ((this.const_mul _).div_const _).continuousAt).mono fun y ↦ mul_eq_zero_of_right _

/-- Off the refined carrier all three corrections vanish as germs in the same copy chart. -/
theorem off_carrier_germs (hz : (slowProjection z) ∈ parameterDomain) (hn : z.1 ∉ refinedCarrier l n) :
    let a := data x l j
    GermEq z (a.common.amplitude n) 0 ∧
    GermEq z ((a.commonCorrected fullStrip (directions B)).amplitude n) 0 ∧
    GermEq z (a.common.pressure n) 0 ∧ GermEq z (a.globalGaussian (directions B) n) 0 :=
  have he :=
    hn ∘ (refined_carrier_factorization hN l n hz).mpr
  common_zero_germs_of_native (data_cutoff_support x l j) _ _
    (currentSource_zero_germ x hN l hs j n z hz he)
    fun _ hk ↦ exterior_copy_germs x hN l hs j n hz hk he
end
variable {z : WavePoint}
theorem native_parameter_domain
    (hz : z ∈ fullStrip.domain) :
    (slowProjection z) ∈ parameterDomain := ((nativeStrip_mem ..).mp hz).1
section
variable (hs : InputSupport x) (hN : geometricThreshold ≤ N0) (l : Label B N0) (j n k) (hz : z ∈ fullStrip.domain) (hk : z ∈ (carrierCells l).carrier n k)
include hs hN hz hk
theorem data_control_alternative :
    let a := data x l j
    z ∈ controlPatch l n k ∨
      (GermEq z (a.cutoff n k) 0 ∨ GermEq z (a.amplitude n k) 0 ∧ GermEq z (a.pressure n k) 0) ∧
      GermEq z (a.source n) 0 :=
  have hp := native_parameter_domain hz
  Or.imp (fun hsource ↦
    have hL := referenceLength_pos l
    have hc := clock_pos l n
    let ⟨q, hnear, hphase, _⟩ := labelCarrier_phaseCell hN l n hz $
      refinedCarrier_subset_broad l n ((refined_carrier_factorization hN l n hp).mpr hsource)
    let ⟨k', hcoord⟩ := mem_iUnion.mp hsource.2
    (carrierCells l).unique n k k' z hk (sourceCell_subset_outer slots.radius_pos hL hc hcoord) ▸
      ⟨hnear, ⟨hz, (fullCopy_eq_relative l n q z hnear ▸ hphase :), sourceCell_time hL hc hcoord⟩, hcoord.1⟩)
    (fun hsource ↦ ⟨exterior_copy_germs x hN l (hs l) j n hp hk hsource,
      currentSource_zero_germ x hN l (hs l) j n _ hp hsource⟩) (em _)
theorem data_control_cover :
    let a := (data x l j).localized k
    z ∈ controlPatch l n k ∨ GermEq z (a.amplitude n) 0 ∧ GermEq z (a.pressure n) 0 := (data_control_alternative x hs hN l j n k hz hk).imp_right fun h ↦
    localized_zero_of_alternative _ h.1
end
set_option maxHeartbeats 1000000 in
theorem cutoff_jets j :
    UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0 controlPatch
      (fun l ↦ (data x l j).cutoff) := by
  refine precomp_linear (congr_germ
    (gaussian_clock_uniform_jets controlConstruction
      (controlClock B N0) meanPatch (s := standardStrip)
      (fun _ _ _ _ ↦ And.left)
      (preparedFor B N0).u_pos (fun _ _ ↦ rfl)
      ⟨_, slotCost_one vectors_det _ gapBudget, 2, control_geometry_bound⟩)
    (g := fun (n, l, k) z ↦ cutoff l n
      ((geometry l n).coordinates k z.2)) ?_) meanProjection
  rintro ⟨n, l, k⟩ z ⟨_, -, ⟨-, -, a, b⟩, c⟩
  exact ((nativeCutoff_profile_germ _ (referenceLength_pos l)
      (clock_pos l n) ⟨c, a.le, b.le⟩).comp_tendsto
      (((geometry l n).coordinates_contDiff k).continuous.comp
        continuous_snd).continuousAt).symm

set_option maxHeartbeats 800000 in
theorem controlPatch_phaseCell (l : Label B N0) n k :
    controlPatch l n k ⊆ ActualPrimaryBounds.phaseCell n (l, k) := by
  intro z hz
  use hz.1
  rw [fullCopy_eq_relative l n k z hz.1]
  use hz.2.1.2.1
  rw [← coordinates_clock l n k]
  have hc := clock_pos l n
  simp only [nativeTimeMap]
  use hz.2.2, (mul_pos hc hz.2.1.2.2.1).le, ((lt_div_iff₀' hc).mp hz.2.1.2.2.2).le
variable {x} in
theorem data_phase l j :
    (data x l j).background.phase = (background l).phase :=
  carrier_phase l j { x.sameCarrier l with }
theorem background_normal (l : Label B N0) n z :
    (background l).normal fullStrip (directions B) n z =
      (signedCoefficients l).normal (productStrip $ nativeStrip nominal standardRegion)
        (PrimaryResidualClass.directions $ commonContext B) n z := rfl
theorem data_normal {x : ActualCycleState B N0} l j n z :
    (data x l j).background.normal fullStrip (directions B) n z =
      (background l).normal fullStrip (directions B) n z := by
  unfold WaveCoefficients.normal
  rw [data_phase]
  rfl
theorem common_bounds
    (hs : InputSupport x) (hN : geometricThreshold ≤ N0)
    {α} j (hj : j ≠ 0)
    (H : CopySourceClass x j α) :
    CommonWaveBounds (data x · j) fullStrip
      (directions B) fullEnvelope α kappa :=
  uniform_common_bounds_from_supported_native _ carrierCells
    (data_cutoff_support x · j · ·)
    (((raw_jets x j hj H).elim $ uniform_localInput_of_coefficients _ $ by
      convert actual_inputs_on (fun n i ↦ controlPatch_phaseCell i.1 n i.2)
        (fun n i y hy hk ↦
          let hi := controlPatch_phaseCell i.1 n i.2 hk
          padded_phaseCell_maps hy hi $ cell_q_range hN i.1.1 hi.2.1)
        (freq := fun n _ ↦ j * (carrier h n : ℝ))
        ((carrier_band.jets Prod.fst _).const_smul j) using 3 <;> try rfl
      exact congrArg (WaveCoefficients.mk _ _ _ _ · _ _ _) (data_phase _ j)).with_cutoff $ cutoff_jets x j)
    (fun l n z _ ↦ fullEnvelope_nonneg l n z)
    (by norm_num [kappa]) (normalFloor_pos B N0)
    (fun l n k z _ hk ↦ data_normal l j n z ▸ chart_normal_lower_on (i := (l,k)) (controlPatch_phaseCell l n k hk))
    (((BandBound.jets inverse_carrier_band Prod.fst _).clm
      (ContinuousLinearMap.mul ℝ ℝ (j : ℝ)⁻¹)).congr_values fun _ _ ↦ by simp; exact (mul_inv ..).symm)
    $ fun l n k z hz hk ↦ data_control_cover x hs hN l j n k hz hk
abbrev ResidualBounds (α : ℝ) : Prop :=
  UniformHarmonicInteraction.UniformVelocity
    standardStrip envelope α
    (fun l ↦ residualBlock (commonContext B) x.state
      (x.blocks l) (x.gaussian l) $ 0)
variable (N l)
def outputBlock :=
  (canonicalParameters l).updateBlock (currentResidual x l) standardStrip N
def outputGood : HarmonicBlock MeanPoint :=
  (canonicalParameters l).goodBlock (currentResidual x l) standardStrip N
def outputGaussian :=
  (canonicalParameters l).gaussianBlock (currentResidual x l) N
theorem assembled_bounds (hs : InputSupport x) (hN : geometricThreshold ≤ N0) {α} (H : ResidualBounds x α) N :
    (∀ i j, UniformWaveClass standardStrip
      envelope α fun l n z ↦ (outputBlock x N l).velocity n i j z) ∧
    (∀ j, UniformWaveClass standardStrip
      envelope (α+1/2) fun l n z ↦ (outputBlock x N l).pressure n j z) ∧
    (∀ i j, UniformWaveClass standardStrip
      envelope (α+1/2-3*kappa)
      $ fun l n z ↦ (outputGood x N l).velocity n i j z) := by
  have hm j hj :=
    (fun h ↦ common_bounds x hs hN j h $ current_source_class x H j h) ((mem_modes N j).mp hj).1
  have hc {δ} {a : Label B N0 → ℤ → ℕ → _}
      (ha : ∀ j ∈ modes N, UniformWaveClass standardStrip envelope δ (a · j)) m :
      UniformWaveClass standardStrip envelope δ fun l n z ↦ (∑ j ∈ modes N, conjugatePair j (a l j n)) m z :=
    (sum _ (fun i z _ ↦ mul_nonneg (sqrt_nonneg _) $ envelope_nonneg i.2 i.1 _) fun j hj ↦ (ha j hj).conjugatePair j m).congr_values fun _ _ ↦ by simp [AddMonoidAlgebra.coeff_sum]
  exact ⟨fun i ↦ hc fun j hj ↦ ((hm j hj).corrected.precomp_linear zeroSection).clm $ .proj i, hc fun j hj ↦ (hm j hj).pressure.precomp_linear zeroSection, fun i ↦ hc fun j hj ↦ ((hm j hj).good.precomp_linear zeroSection).clm $ .proj i⟩

end ActualParticularStageControls
-- === NavierStokes.ActualCycleParameters ===
namespace ActualCycleParameters
open ActualInitialization ActualParticularStageControls CommonWindow ActualPrimary CycleParameters
variable (B N0)
abbrev Index := ActualInitialization.Index B N0
def bandFloor := (preparedFor B N0).N
def fixedParameters : CycleParameters (Index B N0) where
  baseContext := commonContext B
  gauge := geometry.gauge
  strip := standardStrip
  patch := geometry.patch
  coordinate := geometry.coord
  timeExponent := h
  commonIndex := index h
  axial := axial
  particular l := canonicalParameters l
  signed := ActualSignedStageControls.parameters
  rank := rankData
variable {B N0}
theorem signed_carrier (x : ActualCycleState B N0) (l : Index B N0) :
    SameCarrier (x.blocks l) ((fixedParameters B N0).signedBlock x l) :=
  .mk rfl rfl rfl
end ActualCycleParameters
-- === NavierStokes.ActualWaveRegularityData ===
namespace ActualWaveRegularityData
open ActualPrimaryBounds hiding directions
open ActualSignedStageControls hiding directions
open HarmonicCalculus TorusInverse ActualWaveRegularity LinearWaveBounds.GraphDirections LinearWaveBounds.WaveCoefficients RadialPullback Real SignedWaveUpdate SimilarityHomogeneity Geometry TranslationOn LocalSignedRequest ActualParticularStageControls PrimaryTargetBounds PrimaryGeometryAssembly TangentProjection SquaredPartition MeanChartCompatibility BaseContextAssembly Matrix
open ActualPrimary hiding Label
open CurlClassBounds SmoothCovariance
abbrev Index B N0 := SignedLabel B N0
variable {E : Type} {p : SlowPoint} {B N0} (l : Index B N0)
section
variable (s) (request : ℕ → WavePoint → Vec2) (n) (k : Frequency) {x : WavePoint}
  (ht : 0 < p.2.1) (hq0 : chartQ h p ∈ Ioo (1 / 2) 2)
  (hq : chartQ h (nativeParameter l.1 n p) ∈ Icc (1 / 2) 2)
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℕ → WavePoint → E} {α}
def Ordered : Prop :=
  CommonWindow.index h n ≤
    nativeIndex h (cellBand l.1)
theorem phase_deck (hn : Ordered l n) {m} :
    TranslationOn univ (chartDeck m)
      $ (parameters l).base.phase n := fun x _ ↦ chart_phase_periodic _ _ _ hn _ x
theorem radial_deck m :
    TranslationOn univ (chartDeck m)
      $ (parameters l).directions.radialField n := by
  intro x _
  change _ + _ • (radialJacobian _ (_ + 0) • _) =
    _ + _ • (radialJacobian _ _ • _)
  simp
include ht hq0 hq in
theorem near_of_native_band :
    near l n :=
  near_of_band l n ht (Ioo_subset_Icc_self hq0) hq
theorem native_time_pos (hx : x ∈ fullDomain standardRegion) :
    0 < (fullCopy l n k x).1.2.1 := div_pos (mul_pos (Q_pos n) $ standardRegion.time_pos _ hx)
    (Q_pos _)
theorem mask_zero_germ_outside_band (hx : x ∈ fullDomain standardRegion)
    (hq : chartQ h
      (fullCopy l n k x).1 ∉ Icc (1 / 2 : ℝ) 2) :
    mask l k n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(coordinateQ_smooth
      (mul_pos two_pos outgoing.h_pos) (by linarith [outgoing.h_lt_half]) $ native_time_pos l n k hx).continuousAt.comp
      (f := fun y ↦ (fullCopy l n k y).1.2) (fullCopy_smooth l n k).continuous.fst.snd.continuousAt $
      isClosed_Icc.isOpen_compl.mem_nhds hq] with y hy
  rw [mask, spatialMask_eq]
  apply mul_eq_zero_of_left $ of_not_not fun hm ↦ hy $ Ioo_subset_Icc_self $ dyadicProfile_support ▸ hm
theorem signed_phaseCell_or_zero (hx : x ∈ fullStrip.domain) :
    x ∈ phaseCell l n k ∨
      (cutoff l k n =ᶠ[𝓝 x] fun _ ↦ 0) ∨
      (mask l k n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  have hfull := hx.1
  let e1 := fullCopy l n k x
  by_cases hq : chartQ h
      e1.1 ∈ Icc (1 / 2) 2
  by_cases hc : e1.1 ∈
      (domain nominal (preparedFor B N0).N).carrier l.1
  by_cases hk : x ∈ (cells l).carrier n k
  by_cases ht : nativeTime l n k x ∈ Icc (1 / 10) (9 / 10)
  left
  exact ⟨⟨⟨near_of_native_band l n hfull.1 hfull.2 $ nativeSlow_toAbsolute_eq_slowChange .. ▸ hq, hc, hk⟩, hq⟩, ht⟩
  right
  left
  exact cutoff_zero_germ_outside_time l n k ht
  right
  left
  exact zero_germ_of_support
      ((cells l).closed n k)
      (cutoff_support l n k) hk
  right
  right
  filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp fun hs ↦ hc $ native_support_in_carrier l.1
        ⟨hs, native_time_pos l n k hfull⟩).comp_tendsto (fullCopy_smooth l n k).continuous.fst.continuousAt] with y hy
  simp_all [mask, spatialMask_eq]
  exact .inr hy
  right
  right
  exact mask_zero_germ_outside_band l n k hfull hq
variable (x)
def radius : ℝ :=
  x.1.1.1 / qLength (2 * h) x.1.slowPair
theorem radius_smooth : SmOn radius
    $ fullDomain standardRegion :=
  (profileMap_smooth standardRegion).fst.fst.comp
    contDiffOn_fst fun _ ↦ id
theorem signed_raw_zero_outside {x} (hx : x ∈ fullDomain standardRegion)
    (hout : radius x ∉ Ioo (leftRadius nominal)
      (rightRadius nominal)) :
    ((parameters l).copyData s request).amplitude n k x = 0 ∧
    ((parameters l).copyData s request).pressure n k x = 0 := by
  by_cases hm : mask l k n x = 0
  exact (parameters l).raw_zero_of_mask request n k x hm
  have ht := native_time_pos l n k hx
  have hp := profileRadius_pos (F := outgoing) ht $ (preparedFor B N0).radius_pos _ _ $ spatialMask_carrier _ ht hm
  have := profileRadius_sq (F := outgoing) ht
  rw [radius, ← show profileRadius h (fullCopy l n k x).1 = _ from amplitudeRadius_chart _ n $ standardRegion.time_pos _ hx] at hout
  unfold PeriodizedSignedParameters.copyData coefficients homogeneousCoefficients signedVector signedScalar parameters increment amplitudes
    weights cramerNumerator projectedPressure pressureCoefficient target actualTarget
  simp [← zero_empty, stress_zero_of_not_active modulation (by nlinarith) (abs_le.mp (normalizedCoordinates_eta outgoing.h_pos outgoing.h_lt_half ht).le)
      fun ⟨h1, h2⟩ ↦ hout ⟨(sqrt_lt' hp).2 $ by linarith, lt_sqrt_of_sq_lt $ by linarith⟩]
theorem strip_domain_eq : fullStrip.domain =
    windowDomain (fullDomain standardRegion)
      radius (leftRadius nominal)
        (rightRadius nominal) := by
  ext x
  erw [nativeStrip_mem, profileRadius_ratio]
  rfl
theorem full_regular_of_class {α}
    (hf : MemClass fullStrip (fun _ x ↦ sqrt $ fullStrip.zeta x) α f)
    (hz : ∀ n x, x ∈ fullDomain standardRegion →
      radius x ∉ Ioo (leftRadius nominal) (rightRadius nominal) → f n x = 0) n :
    SmOn (f n) (fullDomain standardRegion) := by
  classical
  exact (extension_of_jets hf n (fullDomain_open standardRegion) radius_smooth
    continuousOn_const (leftRadius_pos _) (radii_ordered _)
    (div_pos (FinalSlowBase.edgeExponent_pos nominal) four_pos) one_pos
    (subset_inter strip_domain_eq.ge $ subset_univ _)
    (zero_le_one.trans $ fullStrip.one_le_slow n) (fun _ ↦ rfl)
    fun _ ↦ (mul_one _).symm).congr (left_eq_ite_iff.2 $ hz n · ·)
def signedCopies (request : ℕ → WavePoint → Vec2) :
    CopyData WavePoint Frequency :=
  (parameters l).copyData strip request
variable {x} (hx : x ∈ fullDomain standardRegion)
include hx in
theorem signed_common_raw_zero_outside
    (hout : radius x ∉ Ioo (leftRadius nominal)
      (rightRadius nominal)) :
    (signedCopies l request).common.amplitude n x = 0 ∧
      (signedCopies l request).common.pressure n x = 0 :=
  (signedCopies l request).common_zero_at (signed_raw_zero_outside l strip request n · hx hout)
theorem signed_raw_full_regular
    (ha : MemClass fullStrip
      (fun n x ↦ sqrt (fullStrip.zeta x) *
        envelope l n x) α (signedCopies l request).common.amplitude)
    n :
    SmOn ((signedCopies l request).common.amplitude n)
      (fullDomain standardRegion) :=
  full_regular_of_class (ha.mono_weight fun _ _ _ ↦ by bound [fullEnvelope_le_one l]) (fun n _ hx ho ↦ (signed_common_raw_zero_outside l request n hx ho).1) n
theorem signed_pressure_full_regular (hp : MemClass fullStrip
      (fun n x ↦ sqrt (fullStrip.zeta x) *
        envelope l n x) α (signedCopies l request).common.pressure) {n} :
    SmOn ((signedCopies l request).common.pressure n)
      (fullDomain standardRegion) :=
  full_regular_of_class (hp.mono_weight fun _ _ _ ↦ by bound [fullEnvelope_le_one l]) (fun n _ hx ho ↦ (signed_common_raw_zero_outside l request n hx ho).2) n
def positiveDomain : Set WavePoint :=
  fullDomain standardRegion ∩ {z | 0 < z.1.radialCoord}
theorem positiveDomain_open : IsOpen positiveDomain :=
  (fullDomain_open standardRegion).inter (isOpen_lt continuous_const continuous_fst.fst.fst)
theorem positiveDomain_chart : positiveDomain ⊆ positiveRadialChart :=
  fun _ hx ↦ ⟨hx.2, standardRegion.time_pos _ hx.1⟩
theorem smooth_of_positive {f g : WavePoint → E}
    (hf : SmOn f positiveDomain)
    (hg : ∀ y ∈ fullDomain standardRegion,
      radius y ∉ Icc (leftRadius nominal) (rightRadius nominal) → g y = 0)
    (hfg : ∀ x, GermEq x g 0 → GermEq x f 0) : SmOn f (fullDomain standardRegion) := by
  intro x hx
  apply ContDiffAt.contDiffWithinAt
  by_cases hp : x ∈ positiveDomain
  exact hf.contDiffAt_open positiveDomain_open hp
  refine contDiffAt_const.congr_of_eventuallyEq $ hfg x ?_
  filter_upwards [(fullDomain_open standardRegion).mem_nhds hx,
    (radius_smooth.contDiffAt_open (fullDomain_open standardRegion) hx).continuousAt $ isClosed_Icc.isOpen_compl.mem_nhds
      fun h ↦ hp ⟨hx, (div_pos_iff_of_pos_right (lpos standardRegion _ hx)).1 $ (leftRadius_pos nominal).trans_le h.1⟩] using hg
theorem positive_geometry :
    CylindricalGeometry positiveDomain
      ((parameters l).base.radius n)
      ((parameters l).directions.radialField n)
      (fun _ ↦ (parameters l).directions.angular)
      $ (parameters l).directions.axialField fullStrip n :=
  (piece_geometry standardRegion B n · $ positiveDomain_chart ·)
theorem positive_phase :
    SmOn ((parameters l).base.phase n) positiveDomain := (chart_phase_smooth _ _ n).mono positiveDomain_chart
theorem signed_pressure_coefficients_smooth
    (hp : MemClass fullStrip
      (fun n x ↦ sqrt (fullStrip.zeta x) *
        envelope l n x) α (signedCopies l request).common.pressure)
    n :
    SmoothCoefficients (slowDomain standardRegion.carrier)
      $ ((parameters l).exactBlock strip request).pressure n := by
  apply smooth_conjugatePair
  exact smooth_zeroSection $ signed_pressure_full_regular l request hp
theorem signed_gaussian_coefficients_smooth
    (hg : MemClass fullStrip
      (fun _ x ↦ sqrt $ fullStrip.zeta x) α
      $ (signedCopies l request).globalGaussian (parameters l).directions)
    n i :
    SmoothCoefficients (slowDomain standardRegion.carrier)
      $ ((parameters l).gaussianBlock strip request).velocity n i := by
  apply smooth_conjugatePair
  exact smooth_zeroSection $ contDiffOn_pi.mp (full_regular_of_class hg (fun n _ hx ho ↦
    (signedCopies l request).globalGaussian_zero_at _ (fun k ↦
      (signed_raw_zero_outside l strip request n k hx ho).1) rfl) n) i
end
section
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {a : CopyData D I}
open CopyData
theorem common_pressure_translation {Ω} {v n} {e : I ≃ I} (hcut : ∀ i x, x ∈ Ω → a.cutoff n (e i) (x + v) = a.cutoff n i x) (hp : ∀ i x, x ∈ Ω → a.pressure n (e i) (x + v) = a.pressure n i x) :
    TranslationOn Ω v $ a.common.pressure n :=
  tsum_reindex e $ by unfold localized withCutoff raw; simp_all
theorem common_gaussian_translation
    d {Ω} {v} (hOm : IsOpen Ω)
    {n} {e : I ≃ I}
    (hcut : ∀ i x, x ∈ Ω → a.cutoff n (e i) (x + v) = a.cutoff n i x)
    (ha : ∀ i x, x ∈ Ω → a.amplitude n (e i) (x + v) = a.amplitude n i x)
    (hf : TranslationOn Ω v $ a.source n) :
    TranslationOn Ω v (a.globalGaussian d n) := by
  have : TranslationOn Ω v $ a.globalTail d n :=
    tsum_reindex e fun i x hx ↦ by
      unfold localTail Dfast HarmonicCalculus.along fastField
      simp_all [fderiv_eq hOm $ hcut i]
  have := tsum_reindex e hcut
  simp_all [TranslationOn, globalGaussian, cutoffSum, copySum]
end
theorem signed_coefficient_translations P
    coord (c : Context MeanPoint) (u : State MeanPoint)
    n (hn : Ordered l n) m :
    let a := signedCopies l $ fullRequest strip P coord c u
    let Ω := fullDomain standardRegion
    TranslationOn Ω (chartDeck m) (a.common.amplitude n) ∧
    TranslationOn Ω (chartDeck m)
      ((a.commonCorrected fullStrip (parameters l).directions).amplitude n) ∧
    TranslationOn Ω (chartDeck m) (a.common.pressure n) ∧
    TranslationOn Ω (chartDeck m)
      (a.globalGaussian (parameters l).directions n) := by
  intro a Ω
  let e := Equiv.addRight $ coverIndex (chartGeometry n l.2 l.1).gap m
  have hnat k x : fullCopy l n (e k) (x + chartDeck m) = fullCopy l n k x := by
    have nativePoint_ordered k x : fullCopy l n k x =
        (nativeSlow l.1 $ toAbsolute n x.1,
          (chartGeometry n l.2 l.1).coordinates k x.1.torusCoord) :=
      Prod.ext rfl $ chartGeometry_coordinates _ _ _ hn ..
    simp [nativePoint_ordered, nativeSlow_apply, meanChart_apply, chartDeck, pointDeck]
    exact coordinates_deck ..
  have hreq x : fullRequest strip P coord c u n (x + chartDeck m) = fullRequest strip P coord c u n x :=
    one_smul ℝ (chartDeck m) ▸ fullRequest_torus_frozen ..
  have hcut i x (_ : x ∈ Ω) : cutoff l (e i) n (x + chartDeck m) = cutoff l i n x := by
    grind [cutoff]
  have hamp i x (_ : x ∈ Ω) : a.amplitude n (e i) (x + chartDeck m) = a.amplitude n i x := by
    apply signed_amplitude_deck
    all_goals simp_all [parameters, ActualSignedStageControls.matrix, target, mask, fundamental]
  have hr := common_amplitude_translation a hcut hamp
  refine ⟨hr, commonCorrected_translation a fullStrip _
    (fullDomain_open standardRegion) n
    (fun _ _ ↦ add_zero _)
    (fun x _ ↦ radial_deck l n m x trivial)
    (fun x _ ↦ phase_deck l n hn x trivial) hr, common_pressure_translation hcut fun i x _ ↦ by
    simp [a, signedCopies, PeriodizedSignedParameters.copyData, coefficients,
      homogeneousCoefficients, projectedPressure, (show TranslationOn univ (chartDeck m) ((parameters l).base.normal (productStrip strip)
        (parameters l).directions n) from phaseNormal_translation isOpen_univ
      (fun _ _ ↦ add_zero _) (radial_deck l n m)
      (const _) (const _)
      (phase_deck l n hn)) x trivial]
    unfold parameters signedVector signedScalar ActualSignedStageControls.matrix target mask fundamental normalMotion action
    simp_all,
    common_gaussian_translation _
      (fullDomain_open standardRegion)
      hcut hamp fun _ _ ↦ rfl⟩
variable (l : Label B N0)
  (a : CopyData WavePoint Frequency) (hphase : a.background.phase = (background l).phase)
  (hradius : a.background.radius = (background l).radius)
  {α}
  (ha : MemClass fullStrip (fun _ z ↦ sqrt $ fullStrip.zeta z) α
    a.common.amplitude)
  (hz : ∀ n z, z ∈ fullDomain standardRegion →
    radius z ∉ Ioo (leftRadius nominal) (rightRadius nominal) →
    a.common.amplitude n z = 0)
theorem particular_normal_eq (a : CopyData WavePoint Frequency)
    (hphase : a.background.phase = (background l).phase)
    (hradius : a.background.radius = (background l).radius) n z :
    a.background.normal fullStrip
      (directions B) n z =
      (signedCoefficients l).normal fullStrip
        (parameters l).directions n
        z := by
  unfold normal
  rw [hphase, hradius]
  rfl
theorem full_wave_smooth {f : WavePoint → ComplexVector} {g : WavePoint → ℂ}
    (hf : SmOn f positiveDomain) (hg : SmOn g positiveDomain)
    (hz : ∀ z ∈ fullDomain standardRegion,
      radius z ∉ Icc (leftRadius nominal) (rightRadius nominal) → f z = 0 ∧ g z = 0) :
    SmOn f (fullDomain standardRegion) ∧ SmOn g (fullDomain standardRegion) :=
  (contDiffOn_prod_iff _).1 $ smooth_of_positive (hf.prodMk hg) (fun y hy ho ↦ by simp_all) fun _ ↦ id

theorem wave_zero_at {D} [NormedAddCommGroup D] [NormedSpace ℝ D]
    (a : WaveCoefficients D) s d {n z}
    (hv : a.amplitude n z = 0) (hp : a.pressure n z = 0) :
    a.curlPotential s d n z = 0 ∧ HarmonicCalculus.mode (a.frequency n) (a.phase n) (a.pressure n) z = 0 := by
  unfold curlPotential vectorPotential vectorMode HarmonicCalculus.mode coefficient
  simp [funext_iff, *]

include hphase
theorem particular_phase_smooth n :
    SmOn (a.background.phase n) positiveDomain :=
  hphase ▸ positive_phase l n
include hradius ha hz
theorem particular_normal_smooth n :
    SmOn (fun z ↦ normalCoefficient (a.background.normal fullStrip (directions B) n z)
      (a.common.amplitude n z)) positiveDomain :=
  have he := particular_normal_eq l a hphase hradius n
  normalCoefficient_contDiffOn positiveDomain_open
    ((phaseNormal_contDiffOn (positive_geometry l n) positiveDomain_open $ positive_phase l n).congr fun z _ ↦ he z)
    ((full_regular_of_class ha hz n).mono inter_subset_left) fun z hm ↦
      he z ▸ piece_normal_ne _ _ _ _ $ positiveDomain_chart hm
theorem particular_corrected_smooth n :
    SmOn ((a.commonCorrected fullStrip (directions B)).amplitude n)
      (fullDomain standardRegion) :=
  smooth_of_positive (((full_regular_of_class ha hz n).mono inter_subset_left).add fun x hx ↦
    have g := hradius ▸ positive_geometry l n x hx
    (curlRemainder_contDiffAt _ (g.radius_smooth.inv g.radius_ne) g.radial_smooth contDiffAt_const
      g.axial_smooth $ (particular_normal_smooth l a hphase hradius ha hz n).contDiffAt_open positiveDomain_open hx).contDiffWithinAt) (fun y hy ho ↦ hz n y hy (ho $ Ioo_subset_Icc_self ·)) fun _ h ↦
    (realizedCoefficient_germ h ..).trans (realizedCoefficient_zero ..).eventuallyEq
end ActualWaveRegularityData
-- === NavierStokes.ActualSignedOutputBounds ===
namespace ActualSignedOutputBounds
open ActualSignedStageControls LocalizedWaveBounds ActualWaveRegularityData LabelSumBounds SignedWaveUpdate UniformBlockBounds PeriodizedSignedParameters ContinuousLinearMap CopyData LinearWaveBounds.WaveCoefficients
open ActualPrimaryBounds (actual_inputs_on carrier_band control_maps chart_normal_lower_on fullEnvelope_nonneg inverse_carrier_local normalFloor_pos strip)
variable {B N0} {request : ℕ → WavePoint → Vec2} {x}
section
variable (request : ℕ → WavePoint → Vec2) (l : SignedLabel B N0) (n : ℕ)
def copies : CopyData WavePoint Frequency :=
  (parameters l).copyData strip request
variable (k : Frequency) (hx : x ∈ fullStrip.domain)
include hx
theorem phaseCell_or_raw_zero :
    x ∈ phaseCell l n k ∨ (copies request l).cutoff n k =ᶠ[𝓝 x] 0 ∨
      (copies request l).amplitude n k =ᶠ[𝓝 x] 0 ∧
      (copies request l).pressure n k =ᶠ[𝓝 x] 0 :=
  (signed_phaseCell_or_zero l n k hx).imp id $ .imp id fun hmask ↦
    eventually_and.1 $ hmask.mono $ (parameters l).raw_zero_of_mask request n k
theorem phaseCell_or_localized_zero :
    x ∈ phaseCell l n k ∨
      ((copies request l).localized k).amplitude n =ᶠ[𝓝 x] 0 ∧
      ((copies request l).localized k).pressure n =ᶠ[𝓝 x] 0 := (phaseCell_or_raw_zero request l n k hx).imp_right
    $ localized_zero_of_alternative _
end
section
variable {β : ℝ} (hR : RequestJets β request)
include hR
theorem common_bounds :
    CommonWaveBounds (copies (B := B) (N0 := N0) request) fullStrip (directions B)
      envelope (β + 1 / 2) kappa :=
  uniform_common_bounds_from_supported_native
    (copies request) cells cutoff_support
    ((raw_coefficients_jets hR).elim fun ha _ ↦ (uniform_localInput_of_coefficients _
      (actual_inputs_on (fun _ _ _ hc ↦ hc.1.1) (fun _ _ _ hx hc ↦ control_maps hx hc.1)
        (carrier_band.jets Prod.fst _)) ha $ by norm_num [add_assoc]; simpa).with_cutoff cutoff_local_jets)
    (fun l n z _ ↦ fullEnvelope_nonneg ..)
    (by norm_num [kappa])
    (normalFloor_pos B N0)
    (fun l _ k _ _ hc ↦ chart_normal_lower_on (i := (l, k)) hc.1.1)
    (inverse_carrier_local.restrict_patch id fun _ _ hx ↦ hx.1)
    $ fun l n k x hx _ ↦ phaseCell_or_localized_zero request l n k hx
end
theorem block_bounds {β} (hR : RequestJets β request) :
    (∀ i j, UniformWaveClass strip
      (ActualPrimaryBounds.envelope (B := B) (N0 := N0)) (β + 1 / 2)
      $ fun l n x ↦ ((parameters l).tangentBlock strip request).velocity n i j x) ∧
    (∀ j, UniformWaveClass strip
      (ActualPrimaryBounds.envelope (B := B) (N0 := N0)) (β + 1)
      $ fun l n x ↦ ((parameters l).exactBlock strip request).pressure n j x) ∧
    (∀ i j, UniformWaveClass strip
      (ActualPrimaryBounds.envelope (B := B) (N0 := N0))
      (β + 1 - kappa)
      $ fun l n x ↦ ((parameters l).curlBlock strip request).velocity n i j x) ∧
    (∀ i j, UniformWaveClass strip
      (ActualPrimaryBounds.envelope (B := B) (N0 := N0)) (β + 1 - 3 * kappa)
      $ fun l n x ↦ ((parameters l).goodBlock strip request).velocity n i j x) :=
  have h := common_bounds hR
  (by ring : β + 1 / 2 + 1 / 2 = β + 1) ▸ ⟨fun i ↦ ((h.amplitude.clm $ proj i).precomp_linear zeroSection).conjugatePair 1,
    (h.pressure.precomp_linear zeroSection).conjugatePair 1, fun i m ↦ (((h.curl.clm $ proj i).precomp_linear zeroSection).conjugatePair 1 m).congr_values fun _ _ ↦ by unfold curlBlock subBlock exactBlock tangentBlock blockOfCoefficients coefficientBlock commonCorrected addAmplitude; simp [← pair_sub_apply]; rfl,
    fun i ↦ ((h.good.clm $ proj i).precomp_linear zeroSection).conjugatePair 1⟩
end ActualSignedOutputBounds
-- === NavierStokes.ActualWaveCoefficientPeriodicity ===
namespace ActualWaveCoefficientPeriodicity
open ActualWaveRegularity ActualCycleParameters ActualInitialization ActualWaveRegularityData ActualPrimary Finset ActualParticularStageControls
variable {E : Type} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {Ω : Set D} {shift : D}
abbrev Index B N0 := ActualInitialization.Index B N0
abbrev WaveTranslation (k : Frequency) (n : ℕ) (b : HarmonicBlock MeanPoint)
    (g : VectorCoefficients MeanPoint) : Prop :=
  (∀ i m, TranslationOn geometry.domain (pointDeck k) $ b.velocity n i m) ∧
  (∀ m, TranslationOn geometry.domain (pointDeck k) $ b.pressure n m) ∧
  (∀ i m, TranslationOn geometry.domain (pointDeck k) $ g i m)
theorem fullSection_translation {k : Frequency} {f : WavePoint → E}
    (hf : TranslationOn (fullDomain
      standardRegion) (chartDeck k) f) :
    TranslationOn geometry.domain (pointDeck k) (fun x ↦ f (x,0)) :=
  fun x hx ↦ by simpa [chartDeck] using hf (x, 0) hx
theorem conjugatePair_translation {f}
    (hf : TranslationOn Ω shift f) j m :
    TranslationOn Ω shift (conjugatePair j f m) := by simp_all [pair_apply, TranslationOn]
theorem assembled_translation {N} {f : ℤ → D → ℂ}
    (hf : ∀ j ∈ modes N, TranslationOn Ω shift (f j)) m :
    TranslationOn Ω shift ((∑ j ∈ modes N, conjugatePair j (f j)) m) := by
  intro x hx
  simp
  exact sum_congr rfl fun j hj ↦ by simp_all [pair_apply, TranslationOn]

variable {B N0 : ℕ} (x0 : ActualCycleState B N0) (l : Index B N0) (n : ℕ)
def NativeSourcesPeriodic : Prop :=
  ∀ j ∈ modes x0.residualBand,
    ∀ z ∈ fullDomain standardRegion,
      PeriodicAt (copySource x0 j l n) (slowProjection z)
variable (hn : Ordered l n) (k : Frequency)
include hn
theorem signed_coefficients :
    let p := fixedParameters B N0
    WaveTranslation k n (p.signedBlock x0 l) ((p.signedGaussianBlock x0 l).velocity n) :=
  let ⟨_, hv, hp, hg⟩ := signed_coefficient_translations l _ _ _ _ n hn k
  ⟨fun i ↦ conjugatePair_translation ((fullSection_translation hv).component i) 1,
    conjugatePair_translation (fullSection_translation hp) 1,
    fun i ↦ conjugatePair_translation ((fullSection_translation hg).component i) 1⟩
end ActualWaveCoefficientPeriodicity
-- === NavierStokes.ActualCyclePeriodicity ===
namespace ActualCyclePeriodicity
open ActualWaveRegularity ActualWaveRegularityData TorusInverse ActualInitialization ActualPrimary PhysicalResidualNaturality ActualParticularStageControls
abbrev Index := ActualInitialization.Index
def Periodic {B N0} (x : ActualCycleState B N0) : Prop :=
  ∀ l n, Ordered l n → ∀ k, ActualWaveCoefficientPeriodicity.WaveTranslation k n (x.blocks l) $ x.gaussian l n
theorem initial B N0 : Periodic $ initialCycleState B N0 := by
  intro l n hn k
  and_intros
  all_goals intro i
  all_goals intros
  all_goals apply ActualWaveCoefficientPeriodicity.conjugatePair_translation
  all_goals intro y _
  · simpa [chartDeck] using
      congrFun (piece_exactAmplitude_periodic standardRegion _ _ n hn k (y, 0)) i
  · exact congrArg₂ (· * ·) (congrArg _ $ chart_cutoff_periodic _ _ n hn k (y, 0)) $ chart_pressure_periodic _ _ n hn k (y, 0)
  have hd := TranslationOn.along (fun z _ ↦ chart_cutoff_periodic l.2 _ n hn k z)
    (V := (commonDirections B).fastField n) (fun _ _ ↦ rfl) isOpen_univ (y, 0) trivial
  have ha := chart_amplitude_periodic l.2 _ n hn k (y, 0)
  simp_all [chartDeck, excludedSlotError, GraphDirections.Dfast]
variable {B N0} {σ} {x : ActualCycleState B N0} {P : Index B N0 → ℕ → MeanPoint → ℝ} {S : Index B N0 → ℕ → Set MeanPoint} (H : CycleAnalyticInvariant geometry (commonContext B) tangentBlock P S σ x)
include H in
theorem particular_ordered (T : Periodic x) l n
    (hn : Ordered l n) (k : Frequency) :
    let p := ActualCycleParameters.fixedParameters B N0
    ActualWaveCoefficientPeriodicity.WaveTranslation k n (p.particularBlock x l)
      ((p.particularGaussianBlock x l).velocity n) :=
  open ActualWaveCoefficientPeriodicity in by
  suffices hsource : NativeSourcesPeriodic x l n by
    choose h1 h2 h3 using fun j hj ↦
      let c := canonicalParameters l
      let g := c.geometry n
      let a := c.copyData (currentResidual x l) j
      have view z : meanProjection (z + chartDeck k) =
          (z.1.1, z.1.2 + latticePoint k) := Prod.ext (add_zero _) rfl
      have hcut i z _ : a.cutoff n (Equiv.addRight (coverIndex g.gap k) i) (z + chartDeck k) = a.cutoff n i z :=
        congrArg (c.cutoff n) $ g.coordinates_deck ..
      have hfields i z hz := view z ▸ complexCopy_deck _ j _ g i k z.1.1 (hsource j hj z hz) _
      have hamp := (hfields · · · |>.1)
      And.intro
        (fullSection_translation $ commonCorrected_translation a _ _ (fullDomain_open standardRegion) n
          (fun _ _ ↦ add_zero _) (fun z _ ↦ radial_deck l n k z trivial)
          (fun z _ ↦ carrier_phase l j (H.carrier l) ▸ phase_deck l n hn z trivial) $
          common_amplitude_translation a hcut hamp).component $
      And.intro (fullSection_translation $ common_pressure_translation hcut (hfields · · · |>.2 _))
        (fullSection_translation $ common_gaussian_translation _ (fullDomain_open standardRegion) hcut hamp
          fun z hz ↦ (view z ▸ hsource j hj z hz _ k :)).component
    exact ⟨fun i ↦ assembled_translation (h1 · · i), assembled_translation h2,
      fun i ↦ assembled_translation (h3 · · i)⟩
  intro j _ _ hz Y m
  obtain ⟨hv, hp, hg⟩ := T l n hn m
  obtain ⟨a, b, c⟩ := H.primitives.mean
  have coeff {a} (ha : ∀ i, TranslationOn geometry.domain (pointDeck m) _) :
      CoefficientsOn _ _ 1 (realCoefficients a) (realCoefficients a) :=
    .realCoefficients fun m x hx ↦ by symm; simpa using ha m x hx
  funext i
  symm
  simpa [copySource, currentResidual, residualBlock, add_pointDeck] using (show AffineFrameOn _ (.refl ℝ MeanPoint) _ 1 1 _ _ by
    constructor
    all_goals intros
    all_goals simp [add_pointDeck]
    all_goals rfl).waveResidualCoefficients (fun _ ↦ rfl) geometry.domain_open one_ne_zero
    (t := ofBlock _ _ 0 n) (fun y hy ↦ by simp [add_pointDeck, stateMean, a.periodic n _ _ hy _ m, b.periodic n _ _ hy _ m, c.periodic n _ _ hy _ m]; trivial)
    (fun y _ ↦ congrArg _ $ by change (signedCoefficients l).phase n _ = (signedCoefficients l).phase n _; symm; simpa [chartDeck] using chart_phase_periodic _ _ n hn m (y, 0))
    rfl (coeff <| hv ·) (by simpa [ofBlock] using coeff hp)
    (fun i ↦ by simpa [ofBlock] using coeff (hg i))
    (fun _ _ _ _ ↦ by simp [ofBlock, LabelData.aliasError]) i j (_, Y) hz
include H in
theorem step (h : Periodic x) :
    Periodic $ x.step $ ActualCycleParameters.fixedParameters B N0 := by
  intro l n hn k
  have := particular_ordered H h l n hn k
  have := ActualWaveCoefficientPeriodicity.signed_coefficients x l n hn k
  have := h l n hn k
  simp_all [ActualWaveCoefficientPeriodicity.WaveTranslation, TranslationOn, CycleState.step, CycleState.blocks, CycleParameters.finalBlock, addBlock]
end ActualCyclePeriodicity
end NavierStokes
end

noncomputable section
namespace NavierStokes
open Filter Function Set WeightedClasses ActualCoreSupport ActualCycleParameters ActualPrimaryCoherence CoordinateAlgebra CommonCoverTransport CorrectionInitialization CorrectionStep HarmonicFields HarmonicResidual HarmonicWaveInteraction LinearWaveBounds LocalRankDefect MeanIncrementBounds ParticularWaveAssembly PhysicalCurlCovariance PhysicalMeanDomain RankStateCoherence CoverClockTransport SpatialCurl VariableGaugeMean PhysicalResidualNaturality GaugeStateCoherence PhysicalParticularWave ProblemStatement MeanStateRegularity
open ContinuousLinearMap in
abbrev StageBundle.wave : LinR (Space × ℝ) StageBundle :=
  (fst ℝ _ _).prod $ (0 : LinR (Space × ℝ) Space).prod $ snd ℝ _ _

-- === NavierStokes.CyclePhysicalPrefixes ===
namespace CyclePhysicalPrefixes
open CorrectionState DiagonalJetBounds Finset PhysicalResidualBridge ScaledGraph PolarCharts
open Prod (fst fst_sum snd_sum)
abbrev Components := WavePoint → R3
abbrev ScaledGraph := PhysicalResidualBridge.ScaledGraph
abbrev NativeFields := Components × (WavePoint → ℝ)
variable (G : ScaledGraph)
open PiLp in
def velocityMap : Components →ₗ[ℝ] VelocityField where
  toFun := velocity G
  map_add' a b := by
    ext i
    simp [add_apply, mul_add]
  map_smul' r a := by
    ext i
    simp [smul_apply, mul_left_comm]
def pressureMap : (WavePoint → ℝ) →ₗ[ℝ] PressureField where
  toFun := PhysicalResidualBridge.ScaledGraph.pressure G
  map_add' a b := by
    funext z
    simp [pressure, mul_add]
  map_smul' r a := by
    funext z
    simp [pressure, mul_left_comm]
abbrev meanComponents (m : Triple MeanPoint) (n : ℕ) : Components :=
  fun x ↦ LiftedMeanResidual.tripleVector m n x.1
theorem incrementComponents_eq u n :
    incrementComponents u n = meanComponents u.mean n + u.oscillation n := rfl
def stateFields (c : Context MeanPoint) (p0 : WavePoint → ℝ)
    (u : State MeanPoint) (n : ℕ) : NativeFields :=
  (baseComponents c n + incrementComponents u n, p0 + u.totalPressureIncrement n)
def polarVelocityMap (a : ℝ) (j : Index) :
    VelocityField →ₗ[ℝ] VelocityField where
  toFun v z := CylindricalResidual.frame (polarInput a j z).2
    $ v $ polarCoordinates a j z
  map_add' v w := by
    aesop
  map_smul' r v := by
    aesop
variable (m : Triple MeanPoint) (n) in
def meridionalComponents : Components :=
  fun x ↦ ![m.radial n x.1, 0, m.axial n x.1]
/-- A sequence of states gives one initial field followed by consecutive increments. -/
def increment {E : Type*} [Sub E] (F : ℕ → E) : ℕ → E
  | 0 => F 0
  | k + 1 => F (k + 1) - F k

open StageBundle in
abbrev realize P w :=
  (MixedDiagonalResidual.velocity P w, pressure $ P w)

abbrev realizeWave (F : SpaceTime → Space × ℝ) w :=
  (spatialCurl (fst ∘ F) w, (F w).2)

open LinearMap in
def chartReadout (a : ℝ) (i : Index) (G : ScaledGraph) (w : SpaceTime) :
    NativeFields →ₗ[ℝ] Space × ℝ :=
  ((proj w).comp $ (polarVelocityMap a i).comp $ velocityMap G).prodMap
    ((proj (polarCoordinates a i w)).comp $ pressureMap G)

theorem pressureMap_commonGraph {q} (hq : 0 < q) h k p z :
    pressureMap (commonGraph q h k) p z = q ^ (-(2 * A h)) *
      p (map (commonGraph q h k) z) := by
  change (q ^ (-A h)) ^ 2 * _ = _
  rw [← Real.rpow_mul_natCast hq.le]
  ring_nf

theorem realized_prefix {U} (hU : IsOpen U)
    {S : ℕ → StageBundle.Field} {F}
    (hS : ∀ k, DifferentiableOn ℝ (StageBundle.potential ∘ S k) U)
    (hF : ∀ k, EqOn (realize $ S k) (increment F k) U) J :
    EqOn (realize $ uncutPrefix S $ J + 1) (F J) U := by
  intro w hw
  trans uncutPrefix (increment F) (J + 1) w
  · unfold realize uncutPrefix
    simp only [MixedPeriodicAssembly.velocity, comp_def, map_sum]
    erw [spatialCurl_finset_sum _ _
      $ fun k _ ↦ (hS k).differentiableAt_open hU hw]
    refine .trans ?_ $ sum_congr rfl fun k _ ↦ hF k hw
    ext
    all_goals simp [fst_sum, snd_sum, MixedPeriodicAssembly.velocity, sum_add_distrib]
  simp [uncutPrefix, sum_range_succ', increment, sum_range_sub (F · w)]
end CyclePhysicalPrefixes

-- === NavierStokes.CycleStateCoherence ===
namespace CycleStateCoherence
open CorrectionState ChartScales MeanStageRegularity State ActualPrimary ActualInitialCoherence CommonWindow PrimaryTargetBounds
abbrev BlockBand n m k (b : HarmonicBlock MeanPoint) (g : BlockCoefficients MeanPoint) :=
  BlockFieldsOn (slowDomain $ overlap n m) (bandChartEquiv h n m k)
    (bandVelocityScale h n m) (bandScale n m) b b g 0 g 0 n m
structure WaveOn (n m k : ℕ) (w : Oscillation MeanPoint) (p : OscillatoryScalar MeanPoint)
    (g : Oscillation MeanPoint) : Prop where
  velocity : ∀ x ∈ slowDomain (overlap n m), ∀ θ i,
    w n (x, θ) i = bandVelocityScale h n m * w m (bandChartEquiv h n m k x, θ) i
  pressure : ∀ x ∈ slowDomain (overlap n m), ∀ θ,
    p n (x, θ) = (bandVelocityScale h n m * bandVelocityScale h n m) * p m (bandChartEquiv h n m k x, θ)
  gaussian : ∀ x ∈ slowDomain (overlap n m), ∀ θ i,
    g n (x, θ) i = (bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m) *
      g m (bandChartEquiv h n m k x, θ) i
abbrev BlockWaveOn n m k (b g : HarmonicBlock MeanPoint) :=
  WaveOn n m k b.oscillation b.oscillatoryPressure g.oscillation
abbrev Primitive B :=
  PrimitiveData standardRegion commonGauge.inner commonGauge.outer $ commonContext B
variable {B N0} (x : ActualCycleState B N0)
abbrev SignedPrimitive :=
  Primitive B $ (fixedParameters B N0).afterSigned x
variable {x}
theorem SignedPrimitive.temporal (H : SignedPrimitive x) :
    Primitive B $ (fixedParameters B N0).afterTemporal x := temporalStage_primitive H (leftRadius_pos nominal)
    (radialExponent_pos outgoing.h_nonneg) commonGauge_length rfl ..
theorem SignedPrimitive.rankGeometry (H : SignedPrimitive x) :
    RankGeometry commonGauge rankData standardRegion.carrier (commonContext B)
      $ (fixedParameters B N0).afterTemporal x :=
  rank_geometry_of_primitive H.temporal
theorem wave_stage_band {B n m k u w g q}
    (hi : index h n + k = index h m) (HS : StateBand n m k u)
    (HP : Primitive B $ gaugeWaveStage commonGauge (commonContext B) u w q ⟨0,g,0⟩)
    (HW : WaveOn n m k w q g) :
    StateBand n m k (gaugeWaveStage commonGauge (commonContext B) u w q ⟨0,g,0⟩) := by
  refine reconstruct_on_overlap hi { HP with } ?_
  cases HS
  cases HW
  constructor <;> simp_all [addIncrement, ExcludedErrors.add, State.errGauss, State.errBase, State.errAlias, updated_zeroTriple, mul_add]
variable {n m k} {x : ActualCycleState B N0} in
theorem cycle_next_band (hi : index h n + k = index h m) (HS : StateBand n m k x.state)
    (H : Primitive B x.state) (HP : SignedPrimitive x)
    (HSigned : StateBand n m k $ (fixedParameters B N0).afterSigned x) :
    StateBand n m k (x.step $ fixedParameters B N0).state := by
  let c := commonContext B
  let r := (fixedParameters B N0).afterRank x
  have hr : StateBand n m k r := rank_on_overlap_of_primitive hi HP.temporal $ temporal_on_overlap_of_primitive hi HP HSigned rfl
  refine { hr with aliasError := ?_ }
  intro z hz θ i
  show _ + (pressureAliasState commonGauge c r n _ i - pressureAliasState commonGauge c x.state n _ i) =
    _ * (_ + (pressureAliasState commonGauge c r m _ i - pressureAliasState commonGauge c x.state m _ i))
  rw [hr.aliasError z hz θ i, pressureAlias_on_overlap (u := r) hi (rankStage_primitive HP.temporal HP.rankGeometry
    commonGauge_length _) hr z hz θ i, pressureAlias_on_overlap hi H HS z hz θ i]
  ring
end CycleStateCoherence

-- === NavierStokes.GaussianErrorNaturality ===
namespace GaussianErrorNaturality
open HarmonicCalculus PeriodizedWaveBounds CopyData
theorem copySum_transport {I V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {cut cut' : I → ℝ} {f f' : I → V} {c : ℝ}
    (hc : ∀ i, cut i = cut' i) (hf : ∀ i, f i = c • f' i) :
    (∑' i, cut i • f i) = c • ∑' i, cut' i • f' i := by
  simp [hc, hf, smul_comm _ c, tsum_const_smul'']

theorem globalGaussian_transport {D E I} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] (Γ : EquivR D E) {d} {dr} {a : CopyData D I} {b : CopyData E I} {n nr} {rate c : ℝ} {x} (hcutoff : ∀ i, a.cutoff n i = fun y ↦ b.cutoff nr i $ Γ y) (hfast : Γ (d.fastField n x) = rate • dr.fastField nr (Γ x)) (hamplitude : ∀ i, dr.Dfast (b.cutoff · i) nr (Γ x) ≠ 0 → a.amplitude n i x = c • b.amplitude nr i (Γ x))
    (hsource : a.source n x = (rate * c) • b.source nr (Γ x)) :
    a.globalGaussian d n x = (rate * c) • b.globalGaussian dr nr (Γ x) := by
  unfold globalGaussian cutoffSum copySum
  simp [show a.globalTail d n x = (rate * c) • b.globalTail dr nr (Γ x) from
    (tsum_congr fun i ↦ by
      by_cases dr.Dfast (b.cutoff · i) nr (Γ x) = 0
      all_goals simp_all [localTail, GraphDirections.Dfast, along, ← comp_def, Γ.comp_right_fderiv, smul_smul, mul_right_comm]).trans $
    tsum_const_smul'' _,
    hcutoff, hsource, smul_smul]
  field_simp
end GaussianErrorNaturality

-- === NavierStokes.ActualMeanPotentialRealization ===
namespace ActualMeanPotentialRealization
open HarmonicCalculus AxisymmetricResidual ChartScales CyclePhysicalPrefixes CylindricalResidual PhysicalGraphBounds PhysicalMeanJetBounds PolarCharts
open CorrectionState hiding Lift
open PhysicalResidualBridge
open CorrectionInitialization.CommonWindow (index)
open PressureStream hiding Lift
variable {z : SpaceTime} {a : ℝ} {w : SpaceTime}
abbrev ScaledGraph := PhysicalResidualBridge.ScaledGraph
open ActualInitialization (axial)
variable (G : ScaledGraph)
section
variable (Ψ : MeanPoint → ℝ)
def meridional (x : WavePoint) : R3 :=
  ![streamBeta (G.epsilon • axial) Ψ x.1, 0,
    streamGamma (physicalSpeed G.exponent G.frequency)
      ((0 : R2), G.radialVector) Ψ x.1]
def componentPotential z :=
  pack 0 (G.velocityScale / G.radialScale * Ψ (G.map z).1) 0
end
def cartesianPotential a j
    G Ψ :=
  polarVelocityMap a j $ componentPotential G Ψ
variable (ha : 0 < a)
section
variable (j) (G : ScaledGraph)
include ha
theorem polar_forward v
 (hz : z ∈ validCylindrical a j) :
    polarVelocityMap a j v (cartesianCylinder z) =
      frame (z.2 1) (v z) := by simp [polarVelocityMap, polarInput_forward ha j hz, polarCoordinates_forward ha j hz]
private theorem curl_polar_readout {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (hl : 0 < G.radialScale) (hz : z ∈ validCylindrical a j)
    {B : WavePoint → Fin 3 → V} (hB : ∀ i, SmAt (B · i) (G.map z))
    (L : LinR V ℝ) {w : VelocityField} (hw : ∀ y i, w y i = L (B (G.map y) i)) i :
    frame (-(z.2 1)) (spatialCurl (polarVelocityMap a j w) (cartesianCylinder z)) i =
      G.radialScale * L (CurlClassBounds.cylindricalCurl
        ScaledGraph.radius G.radial angularDirection G.axial B (G.map z) i) := by
  have hh : SmAt w z := (contDiffAt_piLp 2).2 fun i ↦ by
    simp [hw]
    exact L.contDiff.contDiffAt.comp z $ (hB i).comp z $ G.map_smoothAt (mul_pos hl hz.1).ne'
  exact PhysicalCurlCovariance.ScaledGraph.curl_of_scaled_representation hl hz.1
    (fun k ↦ (hB k).diffAt) L hw (A := polarVelocityMap a j w) ((contDiff_frame.contDiffAt.comp _ ((chart_contDiff ha j).comp radialProjection.contDiff).contDiffAt.snd).clm_apply $
      ((polarCoordinates_forward ha j hz).symm ▸ hh).comp _ (polarCoordinates_smooth ha j).contDiffAt).diffAt
    (eventually_of_mem ((validCylindrical_open a j).mem_nhds hz) fun _ hp ↦ polar_forward ha j w hp) i

open CurlClassBounds in
theorem cartesianPotential_curl_forward (hl : 0 < G.radialScale) {Ψ}
    (hz : z ∈ validCylindrical a j)
    (hPsi : SmAt Ψ (G.map z).1) :
    spatialCurl (cartesianPotential a j G Ψ) (cartesianCylinder z) =
      polarVelocityMap a j (velocityMap G $ meridional G Ψ)
        (cartesianCylinder z) := by
  let x := G.map z
  let B (y : WavePoint) : R3 := ![0, Ψ y.1, 0]
  let L := ContinuousLinearMap.mul ℝ ℝ $ G.velocityScale / G.radialScale
  rw [polar_forward ha j _ hz]
  refine (frame_inverse' _ _).symm.trans $ congrArg _ ?_
  ext i
  rw [cartesianPotential, curl_polar_readout ha j G hl hz (B := B) (fun i ↦ by
      fin_cases i; all_goals first | exact hPsi.comp x contDiffAt_fst | exact contDiffAt_const) L (fun p i ↦ by fin_cases i; all_goals simp [componentPotential, B, L]) i, show cylindricalCurl ScaledGraph.radius G.radial angularDirection G.axial B x = meridional G Ψ x by
    have hd V : along V (fun y ↦ Ψ y.1) x = rDeriv Ψ x.1 (V x).1 := congrArg (· $ V x) (hPsi.diffAt.hasFDerivAt.comp x hasFDerivAt_fst).fderiv
    ext i
    fin_cases i
    all_goals simp [cylindricalCurl, B, meridional, streamBeta, streamGamma, graphDr, graphDz,
      divideRadius, hd, ScaledGraph.radius, ScaledGraph.radial, ScaledGraph.axial,
      liftDirection, radialVector, physicalSpeed, RadialPullback.radialJacobian, GraphCalculus.radialSpeed, axial, mul_comm, div_eq_mul_inv]
    all_goals simp [along]]
  simp [L, velocityMap]
  field_simp
  rfl
end
structure GaugeMatches (g : GaugeData $ R2)
    (c : Context MeanPoint) (G : ScaledGraph) (n : ℕ) : Prop where
  epsilon : c.epsilon n = G.epsilon
  exponent : g.exponent = G.exponent
  frequency : g.frequency n = G.frequency
  radialVector : g.radialDirection = G.radialVector
theorem meridional_temporal g h
    index {c} u
    {G n} (H : GaugeMatches g c G n) :
    meridional G (temporalPotential g h index c u n) =
      meridionalComponents
        (temporalIncrementState g h index axial c u) n := by
  cases H
  funext x i
  fin_cases i
  all_goals simp [meridional, meridionalComponents, temporalIncrementState, *]
theorem meridional_rank g r
    c u
    G n (H : GaugeMatches g c G n) :
    meridional G (rankPotential g r c u n) =
      meridionalComponents
        (rankIncrementState g r axial c u) n := by
  cases H
  funext x i
  fin_cases i
  all_goals simp [meridional, meridionalComponents, rankIncrementState, *]
include ha in
theorem wavePoint_eq_graph h n {j} (hw : w ∈ cartesianDomain a j) :
    (commonGraph (Q n) h (index h n)).map (polarCoordinates a j w) =
      (graph h n w, (polarInput a j w).2) := by
  simp only [commonGraph_map (Q_pos n) h _, graph_eq_meanChart, polarCoordinates, pack_zero, pack_one, pack_two, polarInput, chart_eq_localChart ha j hw, localChart_apply]
open PhysicalPolarChart in
theorem angularVector_chart (ha : 0 < a) j (hw : w ∈ cartesianDomain a j) :
    angularVector (radialProjection w) = frame (polarInput a j w).2 (coordinateVector 1) :=
  congrArg (· (coordinateVector 1)) (rotationMap_chart ha hw)
theorem bandAngularField_germ_chart {h} (ha : 0 < a) j {n}
    (Ψ : MeanPoint → ℝ) (hw : w ∈ cartesianDomain a j) :
    bandAngularField h n (A h - 1 / 2) Ψ =ᶠ[𝓝 w]
      cartesianPotential a j (commonGraph (Q n) h $ index h n) Ψ := by
  filter_upwards [(cartesianDomain_open a j).mem_nhds hw] with z hz
  rw [bandAngularField, bandField, ← show _ = graph h n z from congrArg Prod.fst $ wavePoint_eq_graph ha h n hz,
    angularVector_chart ha j hz, ← map_smul]
  exact congrArg _ $ by simp [A, componentPotential, pack, commonGraph, ← Real.rpow_sub $ Q_pos n]
theorem meridional_add_at G {f g} {x}
    (hf : DfAt f x.1) (hg : DfAt g x.1) :
    meridional G (f + g) x = meridional G f x + meridional G g x := by
  funext i
  fin_cases i
  all_goals simp [meridional, streamBeta, streamGamma, graphDz, graphDr, divideRadius,
    fderiv_add hf hg, add_div, add_left_comm, add_comm, add_assoc]
theorem meridionalComponents_updated m t n :
    meridionalComponents (updated m t) n =
      meridionalComponents m n + meridionalComponents t n := by
  funext x
  unfold meridionalComponents updated
  simp
end ActualMeanPotentialRealization

namespace ActualCycleCoherence
open ActualInitialization CorrectionInitialization.ActualPrimary
def state B N0 : ℕ → ActualCycleState B N0 :=
  Nat.rec (initialCycleState B N0) fun _ x ↦ x.step $ fixedParameters B N0
theorem core_ordered {B N0} (l : ActualInitialization.Index B N0) n
    {z} (hz : z ∈ ActualInitialization.geometry.domain)
    (hc : z ∈ refinedCarrier l n) : ActualWaveRegularityData.Ordered l n := by
  have hT := standardRegion.time_pos z.slowPair hz
  exact CommonWindow.index_le (ActualWaveRegularityData.near_of_native_band l n hT hz.2 $
    ((mem_refinedCarrier_iff l n hT).mp hc).2.2).2
end ActualCycleCoherence

-- === NavierStokes.ActualMeanPhysicalData ===
namespace ActualMeanPhysicalData
open CorrectionInitialization.CommonWindow ChartScales MeanStageRegularity PhysicalResidualBridge PhysicalWaveSum PrimaryTargetBounds Real CyclePhysicalPrefixes LocalSignedRequest CorrectionState ActualInitialCoherence ActualInitialMean GaugeMomentBalances ActualMeanPotentialRealization Nat PhysicalMeanJetBounds ValidDyadicBandCover CorrectionInitialization.ActualPrimary SimilarityCoordinates MeanChartCompatibility
open ActualInitialization (axial)
abbrev Scalar := ℕ → MeanPoint → ℝ
theorem bandChart_chart
    n m k (hi : index h n + k = index h m) z :
    bandChartEquiv h n m k ((toAbsolute n).symm z) = (toAbsolute m).symm z := by
  apply (toAbsolute m).injective
  rw [toAbsolute_bandChart hi]
  simp

/-- Coherence uses the common clock at every band; physical evaluation chooses an admissible band. -/
def Atlas.OverlapLaw
    U (degree : ℝ) (f : Scalar) :=
  ∀ n m k, index h n + k = index h m →
    ∀ x, x.1.2 ∈ bandOverlap h U n m →
      f n x = (Q n / Q m) ^ degree * f m (bandChartEquiv h n m k x)
variable {degree}

theorem Atlas.band_iff {n w} :
    w ∈ band h n ↔ w ∈ preterminal ∧ (graph h n w).1.2 ∈ standardRegion.carrier :=
  mem_band_iff.trans $ and_congr_right fun ht ↦
    have hg := graph_q_eq outgoing.h_pos outgoing.h_lt_half n ht
    ⟨fun hq ↦ ⟨graph_time_pos h n ht, hg.symm ▸ hq⟩, fun hc ↦ hg ▸ hc.2⟩

theorem Atlas.compatible {N f} (H : OverlapLaw standardRegion.carrier degree f) :
    Compatible h N fun n ↦ bandField h n degree $ f n := by
  intro n m w hw
  simp_all [bandField, graph_eq_meanChart, band_iff]
  have key {z n m} (hn : ((toAbsolute n).symm z).slowPair ∈ standardRegion.carrier)
      (hm : ((toAbsolute m).symm z).slowPair ∈ standardRegion.carrier) (hi : index h n ≤ index h m) :
      Q n ^ (-degree) * f n ((toAbsolute n).symm z) = Q m ^ (-degree) * f m ((toAbsolute m).symm z) := by
    have hk := add_sub_of_le hi
    have hc := bandChart_chart n m _ hk z
    erw [H n m _ hk _ ⟨hn, by rwa [← hc] at hm⟩, hc, ← mul_assoc, mul_comm $ Q n ^ _, div_rpow (Q_pos n).le (Q_pos m).le, ratioPower_cancel (Q_pos n) $ Q_pos m]
  grind

section
variable (N : ℕ) (degree : ℝ) (f : Scalar)
def Atlas.field :=
  ValidDyadicBandCover.field h N fun n ↦ bandField h n degree $ f n

def Atlas.angularField : VelocityField :=
  fun w ↦ Atlas.field N degree f w • angularVector (PhysicalGraphBounds.radialProjection w)
end

theorem Atlas.field_eq {N f n w} (H : OverlapLaw standardRegion.carrier degree f)
    (hn : N ≤ n) (hb : w ∈ band h n) :
    field N degree f w = bandField h n degree (f n) w :=
  ValidDyadicBandCover.field_eq (compatible H) hn hb

theorem Atlas.field_congr_point {N f w y} (H : Atlas.OverlapLaw standardRegion.carrier degree f)
    (he : physicalPoint h w = physicalPoint h y) :
    Atlas.field N degree f w = Atlas.field N degree f y := by
  have : physicalQ h w = physicalQ h y := congrArg (coordinateQ $ 2 * h) $ congrArg (·.1.2) he
  have hb n : w ∈ band h n ↔ y ∈ band h n := by
    simp_all [mem_band_iff, preterminal]
  by_cases hw : ∃ n : Index N, w ∈ band h n
  rcases hw with ⟨n, hn⟩
  rw [field_eq H n.2 hn, field_eq H n.2 $ (hb _).mp hn]
  simp [bandField, graph_eq_meanChart, he]
  simp_all [Atlas.field, ValidDyadicBandCover.field]

def Atlas.StateOverlap
    U (u : State MeanPoint) :=
  ∀ n m k, index h n + k = index h m →
    StateOn (slowDomain $ bandOverlap h U n m)
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m
section
variable {U u} (H : Atlas.StateOverlap U u)
include H
theorem Atlas.StateOverlap.angular :
    Atlas.OverlapLaw U (A h) u.meanAng :=
  fun n m k hk ↦ bandVelocityScale_div .. ▸ (H n m k hk).mean.angular
theorem Atlas.StateOverlap.pressure :
    Atlas.OverlapLaw U (2 * A h) u.pressure := by
  intro n m k hk x hx
  simpa [bandVelocityScale_div, ← rpow_add $ div_pos (Q_pos n) $ Q_pos m, two_mul] using (H n m k hk).pressure x hx
end

theorem initialized_overlap B N0 :
    Atlas.StateOverlap standardRegion.carrier $ initialized B N0 := initialized_on_overlap B N0
theorem initial_mean_moving B N0 :
    MovingTriple standardRegion commonGauge.inner commonGauge.outer
      (initialized B N0).mean :=
  (initialized_primitive B N0).mean
theorem initial_pressure_moving B N0 :
    MovingField standardRegion commonGauge.inner commonGauge.outer
      (initialized B N0).pressure :=
  (initialized_primitive B N0).pressure (leftRadius_pos nominal)
    (radialExponent_pos outgoing.h_nonneg) commonGauge_length rfl
theorem initial_nativeJets_of_class {α f} (H : MovingField standardRegion commonGauge.inner commonGauge.outer f) (hc : MeanClass strip α f) {N} :
    PhysicalGraphBounds.ChartJets N (slowDomain standardRegion.carrier) id
      (fun _ ↦ h * α) f :=
  meanClass_moving_bandJets (periodic := false) ⟨H.smooth, H.supported⟩ hc
    Q_pos (fun _ n _ ↦ by rw [epsilon, ← rpow_mul (Q_pos n).le]) fun _ _ ↦ le_rfl
abbrev initialStreamScalar (B N0 : ℕ) : Scalar :=
  stageStream B $ primary B N0

open ActualCycleCoherence CycleStateCoherence Atlas TemporalStateCoherence SolenoidalDiagonal
abbrev cycleStreamScalar (B N0 j : ℕ) : Scalar :=
  stageStream B $ (fixedParameters B N0).afterSigned $ state B N0 j

theorem Atlas.OverlapLaw.sub {d U f g} (Hf : Atlas.OverlapLaw U d f) (Hg : Atlas.OverlapLaw U d g) :
    Atlas.OverlapLaw U d (f - g) := by
  intro n m k hk x hx
  simp [Hf n m k hk x hx, Hg n m k hk x hx, mul_sub]

theorem stageStream_overlap {B u} 
    (HS : StateOverlap standardRegion.carrier u)
    (H : Primitive B u)
    (hf : (reconstructState commonGauge (commonContext B) u).pressure = u.pressure)
    (HT : Primitive B $ temporalStageState commonGauge h (index h) axial (commonContext B) u) :
    OverlapLaw standardRegion.carrier (A h - 1 / 2) (stageStream B u) := by
  intro n m k hk
  have ha := leftRadius_pos nominal
  have hd := radialExponent_pos outgoing.h_nonneg
  have Hz := H.axial_reconstructed ha hd commonGauge_length hf
  rw [rpow_sub $ div_pos (Q_pos n) $ Q_pos m, ← bandVelocityScale_div, ← bandScale_div]
  exact (temporalPotential_on (bandScale_pos n m) (bandOverlap_open standardRegion.isOpen)
    (fun _ ↦ And.right) ha hd (gauge_on_overlap hk) (HS n m k hk)
    (context_on_overlap B hk) (clock_band_transport h n m hk)
    (Hz.smooth m) (Hz.periodic m)).add (rankFields_on
    (bandScale_pos n m) (ratioPower_pos (Q_pos n) (Q_pos m) _).ne'
    _ k (bandOverlap_open standardRegion.isOpen)
    (fun _ ↦ And.right) (temporal_on_overlap_of_primitive hk H (HS n m k hk) hf) (context_on_overlap B hk)
    (rank_on_overlap n m) (gauge_on_overlap hk) (rank_geometry_of_primitive HT) HT).2

theorem initialStream_overlap B N0 :
    Atlas.OverlapLaw standardRegion.carrier (A h - 1 / 2) $ initialStreamScalar B N0 :=
  stageStream_overlap (primary_on_overlap B N0) (primary_primitive B N0) rfl $ temporal_primitive B N0

theorem initialStream_moving B N0 :
    MovingField standardRegion commonGauge.inner commonGauge.outer $ initialStreamScalar B N0 :=
  have hd := radialExponent_pos outgoing.h_nonneg
  (temporalPotential_moving (primary_primitive B N0) (leftRadius_pos nominal) hd commonGauge_length rfl h _).add $
    rankPotential_moving (rank_geometry_of_primitive $ temporal_primitive B N0) commonGauge_length
abbrev initialAngular B N0 N :=
  Atlas.angularField N (A h) (initialized B N0).meanAng
abbrev initialPressure B N0 N :=
  Atlas.field N (2 * A h) (initialized B N0).pressure
abbrev initialStream B N0 N :=
  Atlas.angularField N (A h - 1 / 2) $ initialStreamScalar B N0

section
variable {N : ℕ} {f : Scalar}
theorem Atlas.angular_field (H : Atlas.OverlapLaw standardRegion.carrier (A h) f)
    {a} (ha : 0 < a) j n (hn : N ≤ n)
    {w} (ht : w ∈ preterminal)
    (hu : (graph h n w).1.2 ∈ standardRegion.carrier)
    (hw : w ∈ cartesianDomain a j) :
    Atlas.angularField N (A h) f w =
      polarVelocityMap a j
        (velocityMap (commonGraph (Q n) h $ index h n) fun x ↦ ![0, f n x.1, 0]) w := by
  rw [angularField, field_eq H hn $ band_iff.mpr ⟨ht, hu⟩, bandField, angularVector_chart ha j hw]
  simp [velocityMap, ScaledGraph.velocity, wavePoint_eq_graph ha h n hw, AxisymmetricResidual.pack, polarVelocityMap]
  rfl
theorem Atlas.pressure_field (H : OverlapLaw standardRegion.carrier (2 * A h) f)
    {a} (ha : 0 < a) j n (hn : N ≤ n)
    {w} (ht : w ∈ preterminal)
    (hu : (graph h n w).1.2 ∈ standardRegion.carrier)
    (hw : w ∈ cartesianDomain a j) :
    field N (2 * A h) f w =
      pressureMap (commonGraph (Q n) h $ index h n) (f n ·.1) (polarCoordinates a j w) := by
  rw [field_eq H hn $ band_iff.mpr ⟨ht, hu⟩, pressureMap_commonGraph $ Q_pos n,
    wavePoint_eq_graph ha h n hw]
  rfl
end

theorem stageStream_curl {B u N}
    (HS : StateOverlap standardRegion.carrier u)
    (H : Primitive B u)
    (hf : (reconstructState commonGauge (commonContext B) u).pressure = u.pressure)
    (HT : Primitive B $ temporalStageState commonGauge h (index h) axial (commonContext B) u)
    n (hn : N ≤ n) {a} (ha : 0 < a) i {w}
    (ht : w ∈ preterminal)
    (hu : (graph h n w).1.2 ∈ standardRegion.carrier)
    (hw : w ∈ cartesianDomain a i) :
    spatialCurl (angularField N (A h - 1 / 2) $ stageStream B u) w =
      polarVelocityMap a i (velocityMap (commonGraph (Q n) h $ index h n)
        $ meridionalComponents (temporalIncrementState commonGauge h (index h) axial (commonContext B) u) n +
         meridionalComponents (rankIncrementState commonGauge rankData axial (commonContext B)
           $ temporalStageState commonGauge h (index h) axial (commonContext B) u) n) w := by
  have hm : _ ∈ 𝓝 ((commonGraph (Q n) h $ index h n).map $ polarCoordinates a i w).1 := (slowDomain_open standardRegion.isOpen).mem_nhds $ (congrArg Prod.fst $ wavePoint_eq_graph ha h n hw) ▸ hu
  have hd := radialExponent_pos outgoing.h_nonneg
  have hg : GaugeMatches commonGauge (commonContext B) (commonGraph (Q n) h $ index h n) n := by
    rw [commonGauge_eq_similarity]
    exact ⟨rfl, rfl, by simp [similarityGauge, radialFrequency, commonGraph], rfl⟩
  have hfn : SmAt (temporalPotential commonGauge h _ _ u n) _ := ((temporalPotential_moving H (leftRadius_pos nominal) hd commonGauge_length hf h (index h)).smooth n).contDiffAt hm
  have hgn := ((rankPotential_moving (rank_geometry_of_primitive HT) commonGauge_length).smooth n).contDiffAt hm
  refine (spatialCurl_eq_of_eventuallyEq $ EventuallyEq.trans ((field_germ outgoing.h_pos outgoing.h_lt_half (compatible $ stageStream_overlap HS H hf HT) hn $ band_iff.mpr ⟨ht, hu⟩).smul .rfl) $ bandAngularField_germ_chart ha i _ hw).trans $ (polarCoordinates_back ha hw ▸ cartesianPotential_curl_forward ha i _ (rpow_pos_of_pos (Q_pos n) _) (polarCoordinates_valid ha hw) (hfn.add hgn)).trans ?_
  simp [polarVelocityMap, velocityMap, ScaledGraph.velocity, ← Pi.add_def, meridional_add_at _ hfn.diffAt hgn.diffAt, meridional_temporal commonGauge h _ u hg, meridional_rank commonGauge rankData _ _ _ n hg]

end ActualMeanPhysicalData

-- === NavierStokes.ActualSignedCoherence ===
namespace ActualSignedCoherence
open CorrectionInitialization.ActualPrimary ActualInitialCoherence ActualInitialization ActualSignedStageControls ChartScales CommonWindow CorrectionState CurlClassBounds SignedWaveUpdate PrimaryResidualClass ActualPeriodizedSignedRealization
open PhysicalSignedWave hiding coefficientScale
open GaussianErrorNaturality (copySum_transport globalGaussian_transport)
variable {B N0}
def request (B : ℕ) (u : State MeanPoint) :
    ℕ → WavePoint → Vec2 :=
  LocalSignedRequest.fullRequest standardStrip
    geometry.patch geometry.coord (commonContext B) u
variable (l : SignedLabel B N0)
def copies (u : State MeanPoint) :
    PeriodizedWaveBounds.CopyData WavePoint Frequency :=
  (parameters l).copyData standardStrip $ request B u
abbrev chart n m k :=
  cylinderChange h (Q_pos n) (Q_pos m) k
variable (n m)
def coefficientWeight :=
  PhysicalSignedWave.coefficientScale (epsilon h n) (epsilon h m)
    $ bandVelocityScale h n m
def phaseWeight :=
  (carrier h m : ℝ) / (carrier h n : ℝ)
def clockWeight :=
  PhysicalParticularWave.clockWeight h (Q n) $ Q m
theorem carrier_pos n : 0 < (carrier h n : ℝ) := Scaling.carrier_frequency_pos $ epsilon_pos h n
theorem phaseWeight_ne : phaseWeight n m ≠ 0 :=
  div_ne_zero (carrier_pos m).ne' (carrier_pos n).ne'
theorem carrier_phaseWeight :
    (carrier h n : ℝ) * phaseWeight n m = carrier h m := mul_div_cancel₀ _ (carrier_pos n).ne'
theorem harmonic_phaseWeight (j : ℤ) :
    (j : ℝ) * (carrier h n : ℝ) * phaseWeight n m = (j : ℝ) * carrier h m := by grind [carrier_phaseWeight]
section
variable (k : ℕ)
open PhysicalResidualBridge.ScaledGraph (radius) in
theorem chartSpatialFrame (B : ℕ) (hi : index h n + k = index h m) :
    SpatialFrameEquiv (chart n m k) (bandScale n m) radius radius
      ((directions B).radialField n) (directions B).angularField ((directions B).axialField fullStrip n)
      ((directions B).radialField m) (directions B).angularField ((directions B).axialField fullStrip m) := by
  refine ⟨(bandScale_pos n m).ne', fun _ ↦ rfl, ?_, ?_, ?_⟩
  · simpa only [chart_radial, hi] using
      cylinderChange_radial (Q_pos n) (Q_pos m) h (index h n) k
  · intro x
    change cylinderChange h _ _ k (angularDirection x) = angularDirection x
    simp [angularDirection]
  · intro x
    erw [chart_axial, chart_axial]
    exact cylinderChange_axial (Q_pos n) (Q_pos m) h _ k x
theorem chart_fast n m k
    (hi : index h n + k = index h m) x :
    chart n m k ((directions B).fastField n x) =
      clockWeight n m • (directions B).fastField m (chart n m k x) := by
  apply (absoluteChart m).injective
  simp only [map_smul, absoluteChart_bandChart n m k hi, absoluteChart_fast,
    smul_smul, clockWeight,
    PhysicalParticularWave.clockWeight,
    ratioPower_rescale $ Q_pos m]
variable (hi : index h n + k = index h m) (copy : Frequency) (x : WavePoint)
include hi
theorem nativePoint_transport :
    fullCopy l n copy x =
      fullCopy l m copy (chart n m k x) := by
  simp only [ActualPrimaryDynamics.copyPoint, chartCopyPoint, cylinderChange_apply, toAbsolute_bandChart hi]
theorem cutoff_transport :
    cutoff l copy n x =
      cutoff l copy m (chart n m k x) := by
  grind [cutoff, nativePoint_transport]
theorem phase_transport :
    (signedCoefficients l).phase n = fun x ↦
      phaseWeight n m * (signedCoefficients l).phase m (chart n m k x) := by
  simp only [phase_representation, absoluteChart_bandChart n m k hi, phaseWeight]
  field_simp [(carrier_pos m).ne']
theorem carrier_transport :
    (signedCoefficients l).frequency n * (signedCoefficients l).phase n x =
      (signedCoefficients l).frequency m * (signedCoefficients l).phase m (chart n m k x) := by
  simp only [chartCoefficients_phase]
  exact congrArg (absolutePhase l.2 l.1) (absoluteChart_bandChart n m k hi x).symm
theorem normal_transport :
    (signedCoefficients l).normal fullStrip (directions B) n x =
      (phaseWeight n m * bandScale n m) •
        (signedCoefficients l).normal fullStrip (directions B) m (chart n m k x) := by
  unfold WaveCoefficients.normal
  exact phase_transport l n m k hi ▸ (chartSpatialFrame n m k B hi).normal ..
end
variable (u : State MeanPoint)
open SignedStressPrimitive TransportPrimitive PressureStream SimilarityCoordinates LocalSignedRequest in
theorem fullRequest_transport (H : PrimitiveData geometry.region
      geometry.pa geometry.pb (commonContext B) u) (hfixed : (reconstructState geometry.gauge
      (commonContext B) u).pressure = u.pressure) {n m k} (hi : index h n + k = index h m) (HS : StateOn (slowDomain $ overlap n m)
      (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m) {x} (hx : x.1.slowPair ∈ overlap n m) :
    request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x) := by
  obtain ⟨⟨⟨r, t⟩, Y⟩, θ⟩ := x
  let ℓ := bandScale n m
  have hl : 0 < ℓ := bandScale_pos n m
  let C := slowPairChange h (Q n) (Q m)
  let q := coordinateQ geometry.coord
  have transport e {w f a b F} (hM : GaugeMomentBalances.MovingField geometry.region a b F)
      (hS : ScaledOn (slowDomain $ overlap n m) (bandChartEquiv h n m k) w f (F m)) :
      physicalBarSigma geometry.patch e q f (r, t) = w / ℓ * physicalBarSigma geometry.patch e q (F m) (ℓ * r, C t) := by
    let G u := (ℓ * r + u) ^ e * torusAverage (F m) (ℓ * r + u, C t)
    have hG u : (r + u) ^ e * torusAverage f (r + u, t) = w / ℓ ^ e * G (ℓ * u) := by
      simp [G, ← mul_add, fun R ↦ MeanChartCompatibility.torusAverage_coverPull_fiber ℓ C k w (R, t) (hM.smooth m) (hM.periodic m) hx.2 fun _ ↦ hS _ hx, mul_pow]
      field_simp
    simp [physicalBarSigma, physicalSigma, show lengthScale q (C t) = ℓ * lengthScale q t from qLength_slowPairChange (Q_pos n) (Q_pos m) hpos hhalf (standardRegion.time_pos _ hx.1), hl.ne', compactIntegral,
      pastIntegral, totalIntegral, shiftIntegral, shift_eq, transport_dilate hl hG, G, mul_pow]
    field_simp
  have G := context_on_overlap B hi
  have hW := slowDomain_open $ overlap_open n m
  dsimp only [ℓ, C, q] at transport hl
  have := epsilon_pos h m
  simp [request, coefficientWeight, fullRequest, requestedStress, transport 2 (H.theta geometry.a_pos) (HS.thetaResidual G hW hl.ne'), transport 1 (H.axial_reconstructed geometry.inner_pos geometry.exponent_pos geometry.length_eq hfixed) (HS.axialResidual G hW hl.ne'), PhysicalSignedWave.coefficientScale, div_pow, mul_pow, slowPairChange, Prod.map, (epsilon_pos h _).le, show standardStrip.epsilon = epsilon h from rfl]
  constructor
  all_goals field_simp
/-- The signed vector field of one copy, built from the full request of `u`. -/
abbrev signedField copy :=
  signedVector fullStrip (matrix l copy) (target l copy) (request B u) (mask l copy) (fundamental l copy) l.2
section
variable (n m k : ℕ) (hi : index h n + k = index h m) (x : WavePoint) (hR : request B u n x = coefficientWeight n m ^ 2 • request B u m (chart n m k x))
include hi hR
theorem signedVector_of_request copy :
    signedField l u copy n x = bandVelocityScale h n m • signedField l u copy m (chart n m k x) := by
  have := epsilon_pos h n
  have := ratioPower_pos (Q_pos n) (Q_pos m) (A h)
  unfold signedField signedVector signedScalar increment SmoothCovariance.amplitudes target ActualSignedStageControls.matrix mask fundamental
  simp (disch := positivity) [hR, nativePoint_transport l n m k hi, show coefficientScale l n =
          coefficientWeight n m * coefficientScale l m by
          unfold coefficientScale coefficientWeight PhysicalSignedWave.coefficientScale bandVelocityScale velocityWeight
          rw [← ratioPower_comp (Q_pos m)]
          have := epsilon_pos h m
          field_simp, coefficientWeight, PhysicalSignedWave.coefficientScale, Matrix.mulVec_smul, smul_smul, weights_smul_target, show fullStrip.epsilon = epsilon h from rfl, mul_pow, velocityWeight]
  field_simp
theorem common_amplitude_of_request :
    (copies l u).common.amplitude n x =
      bandVelocityScale h n m • (copies l u).common.amplitude m (chart n m k x) :=
  copySum_transport (cutoff_transport l n m k hi · x)
    fun c ↦ (congrArg complexify $ signedVector_of_request l u n m k hi x hR c).trans $ map_smul ..
theorem common_pressure_of_request :
    (copies l u).common.pressure n x =
      (bandVelocityScale h n m * bandVelocityScale h n m) •
        (copies l u).common.pressure m (chart n m k x) := by
  refine copySum_transport (cutoff_transport l n m k hi · x) fun copy ↦ ?_
  let v := signedField l u copy
  let y := chart n m k x
  let r := clockWeight n m
  let c := bandVelocityScale h n m
  let a := phaseWeight n m * bandScale n m
  have hc : clockScale l n = r * clockScale l m := (ratioPower_comp (Q_pos m) _).symm
  show homogeneousPressure _ _ (normalMotion ..) (action ..) (v n x) = _
  erw [normal_transport l n m k hi, show normalMotion l copy n x = (a * r) • normalMotion l copy m y by
    unfold normalMotion
    rw [show normalScale l n = a * normalScale l m from (normalWeight_comp (Q_pos m) (carrier_pos m).ne').symm, hc, nativePoint_transport l n m k hi, smul_smul, mul_mul_mul_comm],
    show action l copy n x = r • action l copy m y by
      simp [action, y, hc, nativePoint_transport l n m k hi, smul_smul],
    show v n x = c • v m y from signedVector_of_request l u n m k hi x hR copy]
  have := ParticularWaveBounds.pressure_value_rescale
      (K := carrier h n) (r := r) (c := c) (s := a) (carrier_pos m).ne'
      (mul_ne_zero (phaseWeight_ne n m) (bandScale_pos n m).ne')
      ((signedCoefficients l).normal fullStrip (directions B) m y)
      (normalMotion l copy m y) (v m y) (action l copy m y $ v m y) 0
  simp only [homogeneousPressure, smul_apply, map_smul, smul_smul,
    smul_zero, mul_comm c r, ← phaseWeight.eq_1, show r * c / a * phaseWeight n m = c * c by
      simp [a, show r = c * bandScale n m from clock_eq_velocity_radial (Q_pos n) (Q_pos m) h]; field_simp [phaseWeight_ne n m, (bandScale_pos n m).ne']] at this ⊢
  exact this
end
variable (H : PrimitiveData geometry.region geometry.pa geometry.pb (commonContext B) u) (hfixed : (reconstructState geometry.gauge (commonContext B) u).pressure = u.pressure) (n m k : ℕ) (hi : index h n + k = index h m) (HS : StateOn (slowDomain (overlap n m)) (bandChartEquiv h n m k) (bandVelocityScale h n m) (bandScale n m) u u n m)
include hi in
theorem coefficientBlock_transport {v p x theta c} :
    let a := signedCoefficients l
    let b := coefficientBlock a.frequency (fun n x ↦ a.phase n (x,0))
      (parameters l).angularFrequency v p
    let y := bandChartEquiv h n m k x
    (v n x = c • v m y → ∀ i, b.oscillation n (x,theta) i = c * b.oscillation m (y,theta) i) ∧
    (p n x = c • p m y → b.oscillatoryPressure n (x,theta) = c * b.oscillatoryPressure m (y,theta)) := by
  simp +contextual [coefficientBlock_velocity, coefficientBlock_pressure, carrier_transport l n m k hi, parameters, mul_assoc]
variable (x : MeanPoint) (hx : x.slowPair ∈ overlap n m) (theta : ℝ) (i : Fin 3)
include H hfixed hi HS hx
theorem exactBlock_velocity_transport :
    ((parameters l).exactBlock standardStrip
      $ request B u).oscillation n (x,theta) i =
    bandVelocityScale h n m *
      ((parameters l).exactBlock standardStrip
        $ request B u).oscillation m (bandChartEquiv h n m k x,theta) i :=
  (coefficientBlock_transport l n m k hi).1
    ((realizedCoefficient_congr_germ (eventually_of_mem (((overlap_open n m).preimage continuous_fst.fst.snd).mem_nhds hx) fun y hy ↦
        common_amplitude_of_request l u n m k hi y $ fullRequest_transport u H hfixed hi HS hy)
      (phase_transport l n m k hi).eventuallyEq ..).eq_of_nhds.trans $ (chartSpatialFrame n m k B hi).realized
      (phaseWeight_ne n m) (carrier_pos n).ne' (carrier_phaseWeight n m) ..) i
theorem gaussianBlock_transport :
    ((parameters l).gaussianBlock standardStrip
      $ request B u).oscillation n (x,theta) i =
      (bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m) *
        ((parameters l).gaussianBlock standardStrip
          $ request B u).oscillation m (bandChartEquiv h n m k x,theta) i := by
  refine (coefficientBlock_transport l n m k hi).1 ?_ i
  rw [mul_right_comm, ← clock_eq_velocity_radial (Q_pos n) (Q_pos m)]
  exact globalGaussian_transport (chart n m k)
    (funext $ cutoff_transport l n m k hi ·) (chart_fast n m k hi _)
    (fun _ _ ↦ (congrArg complexify $ signedVector_of_request l u n m k hi _ (fullRequest_transport u H hfixed hi HS hx) _).trans $ map_smul ..)
    (smul_zero _).symm
theorem exactBlock_pressure_transport :
    ((parameters l).exactBlock standardStrip
      $ request B u).oscillatoryPressure n (x,theta) =
    (bandVelocityScale h n m * bandVelocityScale h n m) *
      ((parameters l).exactBlock standardStrip
        $ request B u).oscillatoryPressure m (bandChartEquiv h n m k x,theta) :=
  (coefficientBlock_transport l n m k hi).2 $ common_pressure_of_request l u n m k hi _ $ fullRequest_transport u H hfixed hi HS hx
end ActualSignedCoherence

-- === NavierStokes.ActualReferenceRebase ===
section
open TorusInverse ActualParticularStageControls

open CorrectionInitialization.ActualPrimary
variable {B N0}
section
variable (x : ActualCycleState B N0)
abbrev StateComparison
    (V : Set Plane) n m k :=
  StateOn (slowDomain V)
    (bandChartEquiv h n m k) (bandVelocityScale h n m)
    (bandScale n m) x.state x.state n m
section
variable (l)
abbrev BlockComparison (V : Set Plane) n m k :=
  BlockFieldsOn (slowDomain V)
    (bandChartEquiv h n m k) (bandVelocityScale h n m)
    (bandScale n m) (x.blocks l) (x.blocks l)
    (x.gaussian l) 0
    (x.gaussian l) 0 n m
abbrev actualCoefficients (j : ℤ) : WaveCoefficients WavePoint :=
  (ActualParticularStageControls.data x l j).common
end
end
end

open ActualInitialization in
abbrev ActualCyclePreservation.Invariant {B N0} σ
    (x : ActualCycleState B N0) :=
  CycleAnalyticInvariant geometry (ActualPrimary.commonContext B)
    tangentBlock envelope refinedCarrier σ x

namespace ActualCycleCoherence
open CorrectionInitialization.ActualPrimary ActualInitialization Complex
variable {B N0 : ℕ}
section
variable (l : ActualInitialization.Index B N0)
theorem core_radius_pos n {z} (hz : z ∈ geometry.domain) (hc : z ∈ refinedCarrier l n) : 0 < z.1.1 := by
  have hT := standardRegion.time_pos z.slowPair hz
  exact (div_pos_iff_of_pos_right $ qLength_pos standardRegion.coord_pos standardRegion.coord_lt_one hT).mp $ (PrimaryTargetBounds.leftRadius_pos nominal).trans_le $ ((mem_refinedCarrier_iff l n hT).mp hc).2.1.1
theorem phase_smooth_positive n :
    SmOn ((tangentBlock l).phase n) (positiveDomain standardRegion.carrier) :=
  (chart_phase_smooth _ _ n).comp zeroSection.contDiff.contDiffOn
    fun z hz ↦ ⟨hz.1, standardRegion.time_pos _ hz.2⟩
end

end ActualCycleCoherence

-- === NavierStokes.ActualParticularCoherence ===
namespace ActualParticularCoherence
open ActualParticularControl (transportedFrame)
open ActualInitialCoherence (overlap overlap_open context_band)
open ActualParticularStageControls (directions canonicalParameters data copySource)
open TorusInverse CorrectionInitialization.ActualPrimary CommonCoverClass ModalFrameTransport ParticularWaveBounds BaseChartJets
open ActualCarrierTransportBase (gap clock)
open ChartScales (nativeIndex Q Q_pos carrier)
open GaussianErrorNaturality (copySum_transport globalGaussian_transport)
open CommonWindow (index)
open ActualGaussianCoverage (nativeCutoff)
open ActualSignedCoherence (chart phaseWeight)
variable {B N0}
abbrev Label := ActualParticularStageControls.Label
section
variable (x : ActualCycleState B N0) (l : Label B N0)
section
variable (j)
abbrev copyData : PeriodizedWaveBounds.CopyData WavePoint Frequency :=
  ActualParticularStageControls.data x l j
def corrected :=
  (data x l j).commonCorrected fullStrip (directions B)
end
theorem transportedFrame_comp d
    (φ ψ : SlowPoint → SlowPoint) r s v w :
    transportedFrame (transportedFrame d φ r v) ψ s w =
      transportedFrame d (φ ∘ ψ) (r*s) (w*v) := by
  simp [transportedFrame, mul_assoc, mul_left_comm, mul_comm, smul_smul]
/-- All three common outputs vanish on a fiber with zero source. -/
theorem common_zero_on_fiber j n z
    (hz : ∀ Y, copySource x j l n (slowProjection z,Y) = 0) :
    (actualCoefficients x l j).amplitude n z = 0 ∧
      (actualCoefficients x l j).pressure n z = 0 ∧
      (copyData x l j).globalGaussian (directions B) n z = 0 :=
  let a := copyData x l j
  have hc k := complexCopy_zero_of_path _ _ _ _ k _ fun _ _ ↦ hz _
  (a.common_zero_at fun k ↦ (hc k).imp id (· _)).imp_right (⟨·, a.globalGaussian_zero_at _ (fun k ↦ (hc k).1) $ hz _⟩)
open ActualSignedCoherence in
theorem raw_outputs {σ}
    (H : ActualCyclePreservation.Invariant σ x)
    n m k (hi : index h n + k = index h m)
    (HS : StateComparison x (overlap n m) n m k)
    (HB : BlockComparison x l (overlap n m) n m k)
    j (hj : j ≠ 0) (z : WavePoint) (hz : z.1.slowPair ∈ overlap n m) :
    (actualCoefficients x l j).amplitude n z =
        velocityWeight h (Q n) (Q m) •
          (actualCoefficients x l j).amplitude m (chart n m k z) ∧
    (actualCoefficients x l j).pressure n z =
        pressureWeight h (Q n) (Q m) •
          (actualCoefficients x l j).pressure m (chart n m k z) ∧
    (copyData x l j).globalGaussian (directions B) n z =
        sourceWeight h (Q n) (Q m) •
          (copyData x l j).globalGaussian (directions B) m (chart n m k z) := by
  let a := copyData x l j
  let φ := parameterChange h (Q n) $ Q m
  let y := meanProjection z
  have hQn := Q_pos n
  have hQm := Q_pos m
  let z' := chart n m k z
  let r := clockWeight h (Q n) $ Q m
  let c := velocityWeight h (Q n) $ Q m
  have hsource Y :
      copySource x j l n (y.1,Y) = transportSource (copySource x j l m) φ k r c (y.1,Y) := by
    have he := HS.source (context_band B
      (fun s hs ↦ standardRegion.time_pos s hs.1) n m k hi)
      (slowDomain_open $ overlap_open n m)
      (bandScale_pos n m).ne' HB j (x := torusPoint _ Y) hz
    rwa [weight_source hQn hQm h, ← clock_mul_velocity hQn hQm] at he
  by_cases hm : index h m ≤ nativeIndex h (cellBand l.1)
  · have hc : clock l m * r = clock l n := (mul_comm _ _).trans $ ratioPower_comp hQm _
    have hg : transportGeometry ((canonicalParameters l).geometry m) k (rate := r) (ratioPower_pos hQn hQm _).ne' =
        (canonicalParameters l).geometry n := by
      simp [canonicalParameters, ActualCarrierTransportBase.geometry, transportGeometry, refineGeometry, Nat.add_assoc, show gap l m + k = gap l n by unfold gap; omega]
      ext : 2
      grind [scaledBasis_apply]
    have hfields copy :
        a.amplitude n copy z =
          c • a.amplitude m copy z' ∧
        a.pressure n copy z =
          pressureWeight h (Q n) (Q m) • a.pressure m copy z' := by
      let p := canonicalParameters l
      let ν a : ℝ := carrier h a
      let K a := j * ν a
      let s := normalWeight (Q n) (Q m) (ν n) $ ν m
      have hnu a := (carrier_pos a).ne'
      have hK a : K a ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hj) $ hnu a
      have hp : r * c / s * (K m / K n) = pressureWeight h (Q n) (Q m) := by
        convert pressure_scaling hQn hQm (hK n) (hK m) h using 3
        simp only [s, K, normalWeight]
        field_simp
      have hd : transportedFrame (p.frame m) φ r s = p.frame n := by
        erw [transportedFrame_comp]
        congr 1
        exacts [funext $ parameterChange_comp h _ _ _ hQm, normalWeight_comp hQm $ hnu m]
      have e := complexCopy_transport (p.frame m) j _ φ (p.geometry m) k r c s
        (ratioPower_pos hQn hQm _).ne' (mul_ne_zero (div_ne_zero (hnu m) $ hnu n) (ratioPower_pos hQn hQm $ 1 / 2).ne') y.1 copy y.2 (Kn := K n) (hK m)
        hsource
      rwa [hd, hg, hp] at e
    have hcut copy : a.cutoff n copy = (a.cutoff m copy $ chart n m k ·) := by
      funext z
      simp [a, data, ParticularParameters.copyData, PeriodizedWaveBounds.complexCopyData, ← hg, ← show (canonicalParameters l).cutoff m ∘ nativeTimeMap r = (canonicalParameters l).cutoff n by
        funext; simp [canonicalParameters, ActualCarrierTransportBase.cutoff, nativeCutoff, nativeTimeMap, ← mul_assoc, hc]]
      exact congrArg _ $ coordinates_transport _ k _ copy $ torusReadout z
    have hc i := congrFun (hcut i) z
    use copySum_transport hc (hfields · |>.1),
      copySum_transport hc (hfields · |>.2), clock_mul_velocity hQn hQm h ▸ globalGaussian_transport _ hcut (chart_fast n m k hi z) (fun copy _ ↦ (hfields copy).1) (hsource y.2)
  · have hm0 Y : copySource x j l m (φ y.1,Y) = 0 :=
      (HarmonicSourceSupport.residualSource_zero_germ_on _ x.state
        ActualInitialization.geometry.domain_open (refinedCarrier_closed l)
        (H.inputSupport l) j hz.2 fun hs ↦ hm $ ActualCycleCoherence.core_ordered l m hz.2 hs).eq_of_nhds
    simp only [common_zero_on_fiber x l j n z fun Y ↦ (hsource Y).trans $ by simp [transportSource, hm0], common_zero_on_fiber x l j m (chart n m k z) hm0, smul_zero, and_self]
theorem phase_transport j {n m k} (hi : index h n + k = index h m) :
    (actualCoefficients x l j).phase n = fun z ↦ phaseWeight n m *
      (actualCoefficients x l j).phase m (chart n m k z) :=
  ActualParticularStageControls.data_phase l j ▸ ActualSignedCoherence.phase_transport l n m k hi
end
end ActualParticularCoherence
namespace ActualCurrentParticularPhysical
open HarmonicCalculus ActualParticularCoherence ActualParticularStageControls
variable {B N0} (x : ActualCycleState B N0) (l : ActualParticularStageControls.Label B N0) (j : ℤ) (n : ℕ)
abbrev copyPotential :=
  (copyData x l j).common.curlPotential fullStrip (directions B) n
def copyPressure :=
  mode ((copyData x l j).background.frequency n)
    ((copyData x l j).background.phase n) $ (copyData x l j).common.pressure n
/-- The realized velocity in the same cylindrical chart as the pressure and potential. -/
def nativeVelocity : WavePoint → ComplexVector :=
  let a := (copyData x l j).commonCorrected fullStrip (directions B)
  vectorMode (a.frequency n) (a.phase n) (a.amplitude n)
end ActualCurrentParticularPhysical

namespace ActualParticularPotentialCoherence
open CorrectionInitialization.ActualPrimary CommonWindow ActualParticularCoherence ActualCurrentParticularPhysical ActualSignedCoherence ActualInitialCoherence ChartScales
theorem potential_weight {Q Qr} (hQ : 0 < Q) (hQr : 0 < Qr) h :
    velocityWeight h Q Qr / ratioPower Q Qr (1 / 2) = ratioPower Q Qr h := by
  grind [velocityWeight, ratioPower_div, A]
variable {B N0 : ℕ}
abbrev Label := ActualParticularStageControls.Label
variable (x : ActualCycleState B N0) (l : Label B N0) {σ : ℝ} (H : ActualCyclePreservation.Invariant σ x)
  (n m k : ℕ) (hi : index h n + k = index h m)
  (HS : StateComparison x (overlap n m) n m k)
  (HB : BlockComparison x l (overlap n m) n m k)
  (j : ℤ) (hj : j ≠ 0)
include H hi HS HB hj
theorem fields_band_full (z : WavePoint)
    (hz : z.1.slowPair ∈ overlap n m) :
    copyPotential x l j n z = ratioPower (Q n) (Q m) h •
      copyPotential x l j m (chart n m k z) ∧
    copyPressure x l j n z = pressureWeight h (Q n) (Q m) •
      copyPressure x l j m (chart n m k z) := by
  let K a := j * (carrier h a : ℝ)
  let e := actualCoefficients x l j
  have hK := harmonic_phaseWeight n m j
  have hp : K n * e.phase n z = K m * e.phase m (chart n m k z) := by
    rw [congrFun (phase_transport x l j hi) z, ← mul_assoc, hK]
  obtain ⟨hu, hpressure, _⟩ := raw_outputs x l H n m k hi HS HB j hj z hz
  exact ⟨potential_weight (Q_pos n) (Q_pos m) h ▸ vectorPotential_scale_of_products hK hp
    (ActualParticularStageControls.data_phase l j ▸ normal_transport l n m k hi z) hu, mode_scale_of_products hp hpressure⟩
end ActualParticularPotentialCoherence

namespace ActualCyclePreservation
open ActualPrimary ActualWaveRegularityData ActualCarrierGeometry BaseContextAssembly CommonWindow PrimaryTargetBounds Finset ActualInitialization ActualPrimaryCovariance BaseChartJets PrimaryGeometryAssembly
variable {z : MeanPoint}
theorem core_active {B N0} l n (hz : z ∈ geometry.domain) (hc : z ∈ refinedCarrier l n) :
    l ∈ activeLabels standardRegion B N0 n := by
  have hT := geometry.region.time_pos _ hz
  have hcore := (mem_refinedCarrier_iff l n hT).mp hc
  refine (mem_activeLabels ..).2 $ mem_biUnion.2 ⟨cellBand _, (near_of_native_band l n hT hz.2 hcore.2.2).2, mem_image.2 ⟨(label _).2, grid_mem_of_box l.1.val.property.1 (fun i ↦ closure_minimal (fun x hx ↦ physicalPosition_bound standardRegion n hx i)
    (isClosed_le (((continuous_apply i).comp $
      SlotColoring.gridReadout.continuous.comp (physicalPosition_continuous n)).abs) continuous_const) ?_) $ nativePoint_position n z _ ▸ nativeSlowCore_physicalBox l $ labelCarrier_slow_core l n hcore.1, rfl⟩⟩
  let ell := qLength (2 * h) z.slowPair
  have hp : 0 < ell := qLength_pos
    (by linarith [outgoing.h_pos])
    (by linarith [outgoing.h_lt_half]) hT
  let f := fun r ↦ ((r * ell, z.1.2), z.2)
  exact (show f (z.1.1 / ell) = z by simp [f, ne_of_gt hp]) ▸ map_mem_closure (by fun_prop) (closure_Ioo (geometry.patch.a_lt_left.trans
        $ geometry.patch.left_lt_right.trans geometry.patch.right_lt_b).ne ▸ hcore.2.1) fun r hrr ↦ by
    refine (nativeStrip_mem nominal standardRegion _).2 ⟨hz, ?_⟩
    rw [profileRadius, normalizedCoordinates_eq]
    change r * ell / ell ∈ Ioo geometry.pa geometry.pb
    grind
end ActualCyclePreservation

-- === NavierStokes.ActualCycleCoherence ===
namespace ActualCycleCoherence
open CorrectionState CorrectionInitialization.ActualPrimary ActualInitialCoherence ActualInitialization ActualSignedCoherence ChartScales Complex CycleStateCoherence Finset HarmonicSourceSupport ActualParticularCoherence CommonWindow
variable (B N0)
abbrev Index := ActualInitialization.Index
def StateCoherent (u : State MeanPoint) :=
  ∀ n m k, index h n + k = index h m → StateBand n m k u
structure Coherent {B N0 : ℕ} (x : ActualCycleState B N0) : Prop where
  state : StateCoherent x.state
  blocks : ∀ l n m k, index h n + k = index h m →
    BlockBand n m k (x.blocks l) (x.gaussian l)
/-- The support and mean data used to transport the two wave corrections. -/
structure StageWaves {B N0 : ℕ} (x : ActualCycleState B N0) (sigma : ℝ) : Prop where
  particularGain : WaveStageGain geometry (commonContext B) x.state
    ((fixedParameters B N0).afterParticular x) $ 1+sigma-kappa
  particularSupport : ∀ l, InputSupportOn geometry.domain (refinedCarrier l)
    ((fixedParameters B N0).particularBlock x l)
    ((fixedParameters B N0).particularGaussianBlock x l).velocity 0
  signedSupport : ∀ l, InputSupportOn geometry.domain (refinedCarrier l)
    ((fixedParameters B N0).signedBlock x l)
    ((fixedParameters B N0).signedGaussianBlock x l).velocity 0
  signedMoving : ∀ i j, GaugeMomentBalances.MovingField geometry.region geometry.pa geometry.pb
    $ SignedMeanGain.covarianceIncrement
      ((fixedParameters B N0).afterParticular x).oscillation
      ((fixedParameters B N0).signedVelocity x) i j

theorem StageWaves.signedPrimitive {B N0} {x : ActualCycleState B N0} {sigma}
    (W : StageWaves x sigma) : SignedPrimitive x :=
  W.particularGain.primitive.waveStage commonGauge _ _ _ W.signedMoving

variable {B N0} {σ} {x : ActualCycleState B N0} (H : ActualCyclePreservation.Invariant σ x) (W : StageWaves x σ) (C : Coherent x)
theorem wave_fields_zero_of_support {U : Set MeanPoint} {K b g}
    (hs : InputSupportOn U K b g.velocity 0)
    (hv : ZeroMode b)
    (hp : ∀ n, b.pressure n 0 = 0)
    (hg : ZeroMode g)
    {n x} (hx : x ∈ U) (hn : x ∉ K n) theta :
    b.oscillation n (x, theta) = 0 ∧ b.oscillatoryPressure n (x, theta) = 0 ∧
      g.oscillation n (x, theta) = 0 := by
  cases hs
  refine ⟨funext fun i ↦ ?_, ?_, funext fun i ↦ ?_⟩
  all_goals
    simp only [HarmonicBlock.oscillation, HarmonicBlock.oscillatoryPressure, Pi.zero_apply]
    rw [← ofReal_eq_zero, ← field_realCoefficients, field_expansion]
    refine sum_eq_zero fun j _ ↦ ?_
    by_cases j = 0
    all_goals simp_all [NonzeroSupportedOn, ZeroMode]
theorem particular_pressure_zero
    (p : CycleParameters $ Index B N0) (x0 : ActualCycleState B N0) l n :
    (p.particularBlock x0 l).pressure n 0 = 0 := by
  simp [CycleParameters.particularBlock, ParticularParameters.updateBlock, funext_iff, assembledBlock, pair_apply, sum_add_distrib, apply_ite (starRingEnd ℂ)]
include H W C
open CycleParameters ParticularParameters in
theorem waves n m k (hi : index h n + k = index h m) :
    let p := fixedParameters B N0
    let next := x.step p
    StateBand n m k (p.afterParticular x) ∧
      StateBand n m k (p.afterSigned x) ∧
      ∀ l, BlockBand n m k (next.blocks l) $ next.gaussian l := by
  intro p next
  classical
  have hp l : BlockWaveOn n m k (p.particularBlock x l) (p.particularGaussianBlock x l) := by
    have hb := C.blocks l n m k hi
    have hr := raw_outputs x l H n m k hi (C.state n m k hi) hb
    have mode_scale {a b r φ ψ j} : a = r • b → φ = ψ →
        (a * character j φ).re = r * (b * character j ψ).re := by
      rintro rfl rfl
      simp
      ring
    constructor
    all_goals
      intro z hz theta
      try intro i
      simp only [particularBlock, particularGaussianBlock, updateBlock, ParticularParameters.gaussianBlock,
        assembledBlock_value, assembledBlock_pressure_value, mul_sum]
      refine sum_congr rfl fun j hj ↦ mode_scale ?_ $ congrArg (· + _) $ hb.phase hz
      simp at hj
      obtain ⟨-, hp, hg⟩ := hr j hj.1 (zeroSection z) hz
      first
      | exact weight_pressure (Q_pos n) (Q_pos m) h ▸ hp
      | exact weight_source (Q_pos n) (Q_pos m) h ▸ congrFun hg i
      | exact congrFun ((realizedCoefficient_congr_germ
            (eventually_of_mem (((slowDomain_open $ overlap_open n m).preimage continuous_fst).mem_nhds
              hz) fun y hy ↦ (hr j hj.1 y hy).1)
            (phase_transport x l j hi).eventuallyEq ..).eq_of_nhds.trans $
          (chartSpatialFrame n m k B hi).realized (phaseWeight_ne n m)
            (by simp [hj, (carrier_pos n).ne']) (harmonic_phaseWeight ..) ..) i
  let Hp := W.particularGain.primitive
  have hz l j z (hx : z ∈ _) hl θ :=
    have hl := mt (ActualCyclePreservation.core_active l j hx) hl
    And.intro (wave_fields_zero_of_support (W.particularSupport l) (p.particularBlock_zero x l) (particular_pressure_zero p x l) (p.particularGaussianBlock_zero x l) hx hl θ)
      (wave_fields_zero_of_support (W.signedSupport l) ((p.signed l).exactBlock_zero _ _) ((p.signed l).exactBlock_pressure_zero _ _) (p.signedGaussianBlock_zero x l) hx hl θ)
  -- the particular `WaveOn` goal left open here is closed together with the signed one below
  have hs := wave_stage_band hi (C.state n m k hi) Hp ?_
  have hw l : BlockWaveOn n m k (p.signedBlock x l) $ p.signedGaussianBlock x l :=
    ⟨exactBlock_velocity_transport l _ Hp rfl n m k hi hs,
      exactBlock_pressure_transport l _ Hp rfl n m k hi hs,
      gaussianBlock_transport l _ Hp rfl n m k hi hs⟩
  refine ⟨hs, wave_stage_band hi hs W.signedPrimitive ?_, fun l ↦
    have H := C.blocks l n m k hi
    have hc := signed_carrier x
    have HP := hp l
    have HS := hw l
    { H with
      velocity := fun y hy θ i ↦ by
        erw [p.finalBlock_oscillation x hc l]
        simp only [Pi.add_apply]
        linear_combination H.velocity y hy θ i + HP.velocity y hy θ i + HS.velocity y hy θ i
      pressure := fun y hy θ ↦ by
        erw [p.finalBlock_pressure x hc l]
        simp only [Pi.add_apply]
        linear_combination H.pressure y hy θ + HP.pressure y hy θ + HS.pressure y hy θ
      gaussian := fun y hy θ i ↦ by
        cases ({ hc l with } : SameCarrier _ $ p.signedGaussianBlock x l)
        cases ({ hc l with } : SameCarrier _ $ p.particularGaussianBlock x l)
        linear_combination (norm := (simp_all [next, CycleState.step, CycleState.blocks, HarmonicBlock.oscillation]; ring1)) H.gaussian y hy θ i + HP.gaussian y hy θ i + HS.gaussian y hy θ i }⟩
  -- both `WaveOn` goals: compare the label sums, the labels outside the active sets contribute zero
  all_goals
    constructor
    all_goals
      intro x hx θ
      intros
      exact sum_eq_mul_sum_of_support _ _ _ _ _ (fun l hl ↦ by simp [hz l n _ hx.1 hl θ, p]) (fun l hl ↦ by simp only [hz l m (bandChartEquiv h n m k x) hx.2 hl θ, Pi.zero_apply, p]) fun l ↦ by first | cases hw l; simp [*] | cases hp l; simp [*, p]
include H W C in
theorem step :
    Coherent $ x.step $ fixedParameters B N0 :=
  ⟨fun n m k hi ↦ cycle_next_band hi (C.state n m k hi) H.primitives W.signedPrimitive
      (waves H W C n m k hi).2.1, fun l n m k hi ↦ (waves H W C n m k hi).2.2 l⟩
end ActualCycleCoherence

end NavierStokes
end

noncomputable section
namespace NavierStokes
open Filter Function Set WeightedClasses CorrectionInitialization ActualCarrierGeometry CorrectionStep LabelSupportPreservation ActualPrimaryCoherence ActualCoreSupport HarmonicFields
-- === NavierStokes.ActualParticularDynamics ===
section
open ActualCarrierTransportBase (gap spatialLabel clock clock_pos referenceLength)
open CommonCoverTransport HarmonicCalculus ActualParticularStageControls CommonCoverSolve TorusInverse ParticularWaveBounds ParticularWaveAssembly ChartScales HarmonicWaveInteraction LinearWaveResidual ClosedNativeWaveIdentities
open BaseContextAssembly (nativeStrip)
open HarmonicResidual (residualBlock residualBlock_zero_mode liftDomain_open liftDomain)
open PrimaryResidualClass (directions directions_radial directions_axial)
open ActualPrimary (clockWindow h commonContext chartCoefficients_angular nativeParameter nominal slots standardRegion temporalVector vectors_det)
open ActualPrimaryDynamics (clockScale copyPoint_smooth copy_shear_function normal_eq_copy_germ velocityScale_pos copyPoint damping_scale normalScale)
open CommonBaseContext (coverPower_temporal fastCoefficient)
open Complex (re reCLM)
open Finset (sum_congr)

open ActualCurrentParticularPhysical (nativeVelocity copyPressure)
open ParticularParameters (updateBlock)
open PhysicalParticularWave (clockWeight)
open PrimaryGeometryAssembly (angularMode_ne_zero)
open ActualParticularControl (transportedFrame transported_normal transported_damping transported_action)
open BaseChartJets (cellBand)

open CommonWindow (index index_le)

open CopyAngularInvariance
variable {D : Type} {B N0 : ℕ}
/-- On the active bands the modal chart reads the native copy point. -/
theorem copyPoint_coordinates (l : Label B N0) n k (hi : index h n ≤ nativeIndex h (cellBand l.1)) z :
    copyPoint l.2 l.1 n k z =
      (nativeParameter l.1 n (slowProjection z),
        nativeTimeMap (clock l n) (((canonicalParameters l).geometry n).coordinates k (torusReadout z))) :=
  (ActualPrimary.chart_nativePoint l.2 l.1 n hi k z.1).trans $
    congrArg (Prod.mk _) (ActualCarrierTransportBase.coordinates_clock l n k z.1.2).symm
section
variable (l : Label B N0)
theorem frame_transport n :
    (canonicalParameters l).frame n =
      transportedFrame ((signedPhase l).frame l.1) (nativeParameter l.1 n)
        (clockScale l.1 n) (normalScale l.1 n) := by
  rfl

theorem framePoint_transport n k z (hi : index h n ≤ nativeIndex h (cellBand l.1)) :
    let w := ModalCopy.framePoint ((canonicalParameters l).geometry n) k (meanProjection z)
    (nativeParameter l.1 n w.1, clockScale l.1 n * w.2) =
      PhaseCalculus.clockReadout (copyPoint l.2 l.1 n k z) := by
  rw [copyPoint_coordinates l n k hi z]
  rfl
end
section
variable (x)
section
variable (l : Label B N0) (j)
theorem invariant_projection {F : Type} (f : MeanPoint → F) :
    Invariant (directions B).angular (f ∘ meanProjection) := by
  have h : meanProjection (directions B).angular = 0 := rfl
  intro z t
  simp_all

theorem native_angular
    n k :
    AngularDataAt ((data x l j).raw k) (directions B)
      ((data x l j).cutoff · k) n :=
  let p := canonicalParameters l
  { chartCoefficients_angular l.2 l.1 n with
    phase := ⟨_, data_phase l j ▸ ActualInitialization.phase_angular_affine l n⟩
    amplitude := invariant_projection $ complexCopyVelocity _ _ _ _ _
    pressure := invariant_projection $ complexCopyPressure _ _ _ _ _ _
    cutoff := invariant_projection fun y ↦ p.cutoff n $ (p.geometry n).coordinates k y.2 }
end
end
theorem native_phase_smooth {x} (l : Label B N0) j n :
    SmOn ((data x l j).background.phase n) fullStrip.domain :=
  data_phase l j ▸ (chart_phase_smooth l.2 l.1 n).mono (piece_domain_positive standardRegion)
section
variable {z : WavePoint}
theorem controlPatch_geometry {l} {n} {k} (hz : z ∈ controlPatch l n k) :
    let p := copyPoint l.2 l.1 n k z
    0 < z.1.1.1 ∧ 0 < z.1.slowPair.1 ∧
    p.1 ∈ (preparedDomain B N0).carrier l.1 ∧
    p.2.2 ∈ Ioo 0 ((signedPhase l).L l.1) ∧
    p.2 ∈ (clockWindow l.1).core := by
  dsimp only
  rw [copyPoint_coordinates l n k (index_le hz.1.2) z]
  have hp := piece_domain_positive standardRegion
    $ show z ∈ (productStrip $ nativeStrip nominal standardRegion).domain from hz.2.1.1
  have ht := mul_pos (clock_pos l n) hz.2.1.2.2.1
  have hu : clock l n * (((canonicalParameters l).geometry n).coordinates k (meanProjection z).2).2 <
      (signedPhase l).L l.1 := by
    simpa only [referenceLength, mul_comm] using (lt_div_iff₀ $ clock_pos l n).mp hz.2.1.2.2.2
  exact ⟨hp.1, hp.2, hz.2.1.2.1, ⟨ht, hu⟩, hz.2.2, ht.le, hu.le⟩

theorem native_normal_match_germ {x : ActualCycleState B N0} j {l n k}
    (hz : z ∈ controlPatch l n k) :
    (data x l j).background.normal (fullStrip)
      (directions B) n =ᶠ[𝓝 z] fun y ↦ ((canonicalParameters l).frame n).normal
        (ModalCopy.framePoint ((canonicalParameters l).geometry n) k (meanProjection y)) := by
  obtain ⟨hR, hT, hp, ht, hc⟩ := controlPatch_geometry hz
  have hr := (copyPoint_smooth l.2 l.1 n k).continuous
  filter_upwards [ActualPrimaryDynamics.normal_eq_copy_germ _ _ n standardRegion k hR hT hc,
    hr.fst.continuousAt.eventually $ ((preparedDomain B N0).isOpen _).mem_nhds hp,
    hr.snd.snd.continuousAt.eventually $ isOpen_Ioo.mem_nhds ht] with y hn hy hty
  rw [data_normal, background_normal, hn, frame_transport, transported_normal,
    framePoint_transport l n k y $ index_le hz.1.2]
  congr 1
  exact .symm $ (signedPhase l).frame_normal _
    ⟨hy, (signedPhase l).interval _ $ Ioo_subset_Icc_self hty⟩

section
variable {x : ActualCycleState B N0}
section
variable {α}
theorem native_tangency_germ
    j
    l n k
    (hz : z ∈ controlPatch l n k) :
    (fun y ↦ normalDot ((data x l j).background.normal
      (fullStrip) (directions B) n y)
      $ (data x l j).amplitude n k y) =ᶠ[𝓝 z] fun _ ↦ 0 := by
  filter_upwards [native_normal_match_germ j hz] with y hy
  exact hy ▸ complexCopy_tangent _ j _ _ k _

theorem native_rawJets {j} (hj : j ≠ 0) (Hs : CopySourceClass x j α) {l} {n} {k} (hz : z ∈ controlPatch l n k) :
    RawJetsAt ((data x l j).raw k)
      (fullStrip) (directions B)
      ((data x l j).cutoff · k) n z := by
  obtain ⟨ha,hp⟩ := raw_jets x j hj Hs
  change RawJetsAt
    { background l with
      phase := (data x l j).background.phase
      frequency := (data x l j).freq
      amplitude := fun m ↦ (data x l j).amplitude m k
      pressure := fun m ↦ (data x l j).pressure m k }
    fullStrip (directions B) ((data x l j).cutoff · k) n z
  rw [data_phase]
  exact ActualPrimaryDynamics.chart_rawJets standardRegion l.2 l.1 n
    (piece_domain_positive standardRegion hz.2.1.1)
    (f := ((data x l j).amplitude · k)) (p := ((data x l j).pressure · k))
    (ψ := ((data x l j).cutoff · k)) (data x l j).freq
    (ha.smoothAt (n,l,k) z ⟨hz.2.1.1,hz⟩)
    (hp.smoothAt (n,l,k) z ⟨hz.2.1.1,hz⟩).diffAt
    ((cutoff_jets x j).smoothAt (n,l,k) z ⟨hz.2.1.1,hz⟩)
end
theorem frequency_ne
    l j (hj : j ≠ 0) n :
    (data x l j).background.frequency n ≠ 0 :=
  mul_ne_zero (mod_cast hj) (ActualSignedCoherence.carrier_pos n).ne'
end
end
theorem readout_character x (l : Label B N0) j n z :
    let a := (data x l j).background
    carrier (a.frequency n) (a.phase n) z =
      character j ((x.blocks l).frequency n * (x.blocks l).phase n z.1 +
        (x.blocks l).angularFrequency n * z.2) :=
  (mul_comm _ (j : ℝ) ▸ carrier_fullPhase (x.blocks l) j n (ActualSignedCoherence.carrier_pos n).ne' z :)
theorem update_represents {x : ActualCycleState B N0} (l : Label B N0) N :
    (outputBlock x N l).oscillation =
      (fun n z i ↦ ∑ j ∈ modes N, (nativeVelocity x l j n z i).re) ∧
    (outputBlock x N l).oscillatoryPressure =
      (fun n z ↦ ∑ j ∈ modes N, (copyPressure x l j n z).re) := by
  have value j n z {f} (hf : Invariant (directions B).angular f) :
      let a := (data x l j).background
      mode (a.frequency n) (a.phase n) f z =
        f (zeroSection z.1) * character j ((x.blocks l).frequency n * (x.blocks l).phase n z.1 +
          (x.blocks l).angularFrequency n * z.2) := by
    simp only [HarmonicCalculus.mode, readout_character, invariant_eq_zeroSlice hf z.1 z.2]
    rfl
  constructor
  · funext n z i
    rw [outputBlock, updateBlock, assembledBlock_value]
    apply sum_congr rfl
    intro j hj
    exact congrArg re (value j n z $ (AngularData.commonCorrected_invariant _ (native_angular x l j n) 0).map fun v ↦ v i).symm
  funext n z
  rw [outputBlock, updateBlock, assembledBlock_pressure_value]
  apply sum_congr rfl
  intro j hj
  exact congrArg re (value j n z $ AngularData.common_pressure_invariant $ native_angular x l j n).symm
abbrev SourceClasses (x : ActualCycleState B N0) N α :=
  ∀ j ∈ modes N, CopySourceClass x j α
section
variable {x : ActualCycleState B N0} (hs : InputSupport x) (hN : geometricThreshold ≤ N0)
include hs hN
variable {α} (N) (Hs : SourceClasses x N α) (l : Label B N0)
include α Hs
theorem wave_smooth {j} (hj : j ∈ modes N) n :
    (∀ i, SmOn (nativeVelocity x l j n · i) (liftDomain standardStrip.domain)) ∧
    SmOn (copyPressure x l j n) (liftDomain standardStrip.domain) :=
  have h := common_bounds x hs hN j ((mem_modes N j).mp hj).1 (Hs j hj)
  ⟨fun i ↦ contDiffOn_mode _ (native_phase_smooth l j n) $ contDiffOn_pi.mp (h.corrected.smooth l n) i,
    contDiffOn_mode _ (native_phase_smooth l j n) $ h.pressure.smooth l n⟩
theorem cycle_context_linear_cancellation (hBand : (residualBlock (commonContext B) x.state (x.blocks l) (x.gaussian l) 0).BandLimited N) n (z : WavePoint) (hz : z.1 ∈ standardStrip.domain)
    :
    linearBlockField (commonContext B) (x.blocks l) (outputBlock x N l) n z +
      (residualBlock (commonContext B) x.state (x.blocks l) (x.gaussian l) 0).oscillation n z =
      (outputGood x N l).oscillation n z + (outputGaussian x N l).oscillation n z := by
  rw [(show linearBlockField (commonContext B) (x.blocks l) (outputBlock x N l) n z =
      fun i ↦ ∑ j ∈ modes N, ((ActualParticularCoherence.corrected x l j).harmonicResidual
        fullStrip (directions B) n z i).re by
      rw [linearBlockField, withCarrier_of_same (show SameCarrier (x.blocks l) (outputBlock x N l) from ⟨rfl,rfl,rfl⟩),
        (update_represents l N).1, (update_represents l N).2,
        real_linearResidual_sum (Vth := angularDirection) _
        (liftDomain_open standardStrip.isOpen_domain) _ _ _
        (ActualInitialization.radialDirection_smooth B n) contDiffOn_const
        (ActualInitialization.axialDirection_smooth B n) _ _ _
        (fun j hj ↦ (wave_smooth hs hN N Hs l hj n).1) (fun j hj ↦ (wave_smooth hs hN N Hs l hj n).2)
        hz, ← LiftedMeanResidual.complexBase_eq]
      funext i
      apply sum_congr rfl
      intro j hj
      exact congrArg (fun f ↦ (f i).re)
        (congrFun (harmonicResidual_eq_context (c := commonContext B)
          (s := nativeStrip nominal standardRegion) (ActualParticularCoherence.corrected x l j)
          n rfl rfl (by funext x i; fin_cases i <;> rfl)) z).symm)]
  refine finite_cancellation _ N hBand
    (residualBlock_zero_mode _ _ _ _ _)
    (fun j n z ↦ (ActualParticularCoherence.corrected x l j).harmonicResidual fullStrip
      (directions B) n $ z)
    (fun j n z => (data x l j).globalGood fullStrip
      (directions B) n $ zeroSection z)
    (fun j n z => (data x l j).globalGaussian (directions B) n $ zeroSection z) n z ?_
  intro j hj i
  have Hs := Hs j hj
  have hg := AngularData.globalGood_invariant fullStrip (native_angular x l j) n
  have he := AngularData.globalGaussian_invariant (native_angular x l j n)
    $ invariant_projection (blockSource (currentResidual x l) j n)
  replace hj := ((mem_modes N j).mp hj).1
  have hh := congrFun (PeriodizedWaveBounds.CopyData.common_cancellation _ _ (data_cutoff_support x l j)
    fullStrip (directions B) ?_ n hz) i
  erw [readout_character, invariant_eq_zeroSlice hg z.1 z.2, invariant_eq_zeroSlice he z.1 z.2] at hh
  exact hh
  intro n k z hy hk
  rcases data_control_alternative x hs hN l j n k hy hk with hz | he
  · refine (native_rawJets hj Hs hz).cancellation (native_angular x l j n k) _ (smul_eq_zero_of_right _ $ add_eq_zero_iff_eq_neg.2 ?_)
    obtain ⟨hR,hT,_,_,hc⟩ := controlPatch_geometry hz
    have hindex := index_le (h := h) hz.1.2
    have hr := actual_modal_control x j hj Hs realPart
    have hi := actual_modal_control x j hj Hs imagPart
    refine NativePrincipalEquations.complexCopyCoefficients_principal_at
      (s := fullStrip)
      (L := (canonicalParameters l).length) meanProjection (data x l j).background n k
      (hr.1 l n hz.1 k) (hi.1 l n hz.1 k)
      ((hr.2.smoothAt (n,l,k) (meanProjection z) ⟨hz.2.1.1,hz⟩).diffAt)
      ((hi.2.smoothAt (n,l,k) (meanProjection z) ⟨hz.2.1.1,hz⟩).diffAt)
      hz.2.1 hz.2.1.2.2
      (frequency_ne l j hj n)
      (native_normal_match_germ j hz).eq_of_nhds ?_ ?_ fun v ↦ ?_
    ·
        rw [frame_transport, transported_damping, framePoint_transport l n k z hindex,
          data_normal, background_normal, (normal_eq_copy_germ _ _ n standardRegion k hR hT hc).self_of_nhds]
        let N := (signedPhase l).phase.normal l.1 $ PhaseCalculus.clockReadout $ copyPoint l.2 l.1 n k z
        change clockScale _ n * (j^2 * (epsilon h (cellBand l.1) *
            (carrier h (cellBand l.1) : ℝ)^2 * ‖N‖^2)) =
          epsilon h n * (j * (carrier h n : ℝ))^2 * ‖normalScale _ n • N‖^2
        rw [mul_left_comm, ← damping_scale _ n N, mul_pow]
        ring
    ·
          rw [show slotDirection _ = fastCoefficient h _ n • temporalVector by
              apply (coverPower $ gap l n).injective
              conv_lhs => erw [CoverClockTransport.slotDirection_transport]
              rw [show slotDirection _ =
        timeCoefficient h _ •
          temporalVector by
                  have he := ActualSignedGeometry.slotGeometry_basis slots vectors_det
                    (spatialLabel l) 0 (0,1)
                  simp at he
                  exact he, map_smul,
                show coverPower _ temporalVector =
                  Tg ^ gap l n • temporalVector from
                    coverPower_temporal _, smul_smul, smul_smul]
              change (clockWeight h _
                  _ *
                  timeCoefficient h (cellBand _)) •
                  temporalVector = _
              congr 1
              unfold fastCoefficient timeCoefficient PhysicalParticularWave.clockWeight PhysicalParticularWave.ratioPower
              rw [← show index h n + gap l n = _ from Nat.add_sub_of_le hindex, pow_add]
              field_simp [(Real.rpow_pos_of_pos (Q_pos $ cellBand _)
                _).ne']]
          change fastCoefficient h _ n • (0, temporalVector) = _
          simp
    apply smul_right_injective _ (velocityScale_pos l.1 n).ne'
    simpa only [frame_transport, transported_action, framePoint_transport l n k z hindex, SignedWaveUpdate.shear_smul, _root_.smul_apply, map_smul, smul_smul, mul_comm] using! (copy_shear_function l.2 l.1 n k (fun _ ↦ v) hR hT).symm
  exact cancellation_of_exterior_germ _ _ _ $ he.1.imp_right fun h ↦ ⟨h.1, h.2, he.2⟩
theorem full_divergence_zero
    n (z : WavePoint) (hz : z.1 ∈ standardStrip.domain) :
    cylindricalDivergence ((commonContext B).operators.radius ·.1)
      (radialDirection (commonContext B) n) angularDirection
      (axialDirection (commonContext B) n)
      (fun y i ↦ ((outputBlock x N l).oscillation n y i : ℂ)) z = 0 := by
  rw [(update_represents l N).1]
  push_cast
  apply divergence_sum_map_zero (v := fun j ↦ nativeVelocity x l j n)
    (Complex.ofRealCLM.comp reCLM)
  · intro j hj i
    exact (((wave_smooth hs hN N Hs l hj n).1 i).contDiffAt_open
      (liftDomain_open standardStrip.isOpen_domain) hz).diffAt
  · intro j hj
    rw [show radialDirection (commonContext B) n = _ from (directions_radial _ _).symm,
      show axialDirection (commonContext B) n = _ from
        (directions_axial (s := standardStrip) rfl).symm]
    have Hs := Hs j hj
    replace hj := ((mem_modes N j).mp hj).1
    apply (data x l j).common_divergence_zero _ (data_cutoff_support x l j) _ _ ?_ n hz
    intro m k y hy hk
    rcases data_control_cover x hs hN l j m k hy hk with hc | ha
    exact native_divergence_zero_at m k y (native_rawJets hj Hs hc) (frequency_ne l j hj m) $ native_tangency_germ j l m k hc
    exact PeriodizedWaveBounds.waveDivergence_of_zero_germ _ _ (PeriodizedWaveBounds.waveOffSupport _ _ _ ha.1).2
theorem cycle_modeSolenoidal
    :
    ModeSolenoidal standardStrip (commonContext B) (outputBlock x N l) :=
  modeSolenoidal_of_full _ _ (fun n ↦ (smooth_zeroSection $ native_phase_smooth (x := x) l 1 n).congr fun _ _ ↦ left_eq_add.2 $ mul_zero _)
    (fun _ ↦ (x.sameCarrier l).angular ▸ angularMode_ne_zero _ _ _)
    (fun n i ↦ smooth_sum_conjugatePair _ fun j hj ↦ smooth_zeroSection $ contDiffOn_pi.mp ((common_bounds x hs hN j ((mem_modes N j).mp hj).1 $ Hs j hj).corrected.smooth l n) i)
    $ full_divergence_zero hs hN N Hs l
end
end
-- === NavierStokes.ActualParticularGaussian ===
section
open TorusInverse ActualParticularStageControls ActualCarrierTransportBase LabelSumBounds ActualGaussianCoverage ActualInitialExcluded ChartScales
open ActualPrimary (length_sign slots standardRegion upper certificate h modulation)
open Real
variable {B N0} {z : WavePoint}
def clockUpper :=
  ActualSignedGeometry.powerBound (1 + h)
theorem clockUpper_pos : 0 < clockUpper :=
  zero_lt_one.trans_le $ ActualSignedGeometry.powerBound_one _
section
variable (l : Label B N0)
def transportedLength n :=
  referenceLength l /
    clock l n
def lengthLower := gaussianLengthLower / clockUpper
end
def theta (l : Label B N0) n k z :=
  ((geometry l n).coordinates k (torusReadout z)).2 /
    transportedLength l n
theorem localGaussian_central_zero x j
    {l : Label B N0} {n k} {z} (hz : z ∈ controlPatch l n k)
    (hm : |theta l n k z - 1 / 2| < 1 / 5) :
    (data x l j).localGaussian (directions B) n k =ᶠ[𝓝 z] fun _ ↦ 0 := by
  have := ((geometry l n).coordinates_contDiff k).continuous
  apply PeriodizedWaveBounds.CopyData.localGaussian_zero_of_cutoff_one
  exact ((nativeCutoff_profile_germ slots.radius_pos (referenceLength_pos l)
    (clock_pos l n) ⟨hz.2.2, hz.2.1.2.2.1.le, hz.2.1.2.2.2.le⟩).trans $
    (GaussianTailFlat.profile_eventually_one $ by simpa [theta, transportedLength, canonicalParameters, div_div_eq_mul_div, mul_comm] using hm).comp_tendsto
      (by fun_prop : ContinuousAt _ _)).comp_tendsto (by fun_prop : ContinuousAt _ _)

section
variable (x : ActualCycleState B N0) (hs : InputSupport x) (hN : geometricThreshold ≤ N0) {α}
include hs hN
open LocalizedGaussianBounds in
theorem globalGaussian_all_gains
    j (hj : j ≠ 0)
    (H : CopySourceClass x j α)
    β :
    UniformClass fullStrip (fun _ _ z ↦ sqrt $ fullStrip.zeta z) β
      (fun l ↦ (data x l j).globalGaussian $ directions B) := by
  have hw : PeriodizedWaveBounds.IndexedJets fullStrip
      (fun n (i : Label B N0 × Frequency) ↦ controlPatch i.1 n i.2)
      (fun n i ↦ fullStrip.waveWeight (ActualPrimaryBounds.fullEnvelope i.1 n)) α
      (fun n i ↦ currentSource x j i.1 n) :=
    (show UniformWaveClass fullStrip ActualPrimaryBounds.fullEnvelope α (currentSource x j) from
      WeightedJets.precomp_linear H meanProjection).restrict_patch (Prod.map id Prod.fst)
  have hflat := indexed_gaussian_weighted_all_gains
    (indexedCutoffError_wave_class (directions B)
      (cutoff_jets x j)
      ((CommonBaseContext.context_operator_bounds certificate modulation
    upper B standardRegion
    $ CommonWindow.index_le_native h).fastCoefficient) (raw_jets x j hj H).1 hw)
    (h := h) rfl (fun n (li : Label B N0 × Frequency) ↦ theta li.1 n li.2) (fun n li ↦ transportedLength li.1 n)
    lengthLower (div_pos gaussianLengthLower_pos clockUpper_pos) (fun n i _ hz ↦ by
      have hd := CommonWindow.distance hz.1.2
      rw [lengthLower, div_mul_eq_mul_div]
      exact div_le_div₀ (referenceLength_pos i.1).le (by
        simpa [referenceLength, length_sign] using gaussianLength_near i.1 n hz.1)
        (clock_pos i.1 n) (ActualSignedGeometry.dyadic_ratioPower_le hd.1 hd.2 _))
    (div_pos (prepared_gaussian_rate_pos (preparedFor B N0)) clockUpper_pos)
    (fun _ _ _ _ hz ↦ control_envelope_bound hz)
    (fun _ _ _ _ hz hm ↦ localGaussian_central_zero x j hz hm) β
  exact uniform_globalGaussian_class (data x · j) carrierCells
    (data_cutoff_support x · j) (directions B) hflat (fun _ _ _ _ ↦ sqrt_nonneg _)
    (fun l n i z hz hk ↦ by
      rcases data_control_alternative x hs hN l j n i hz hk with hc | ⟨hc, hf⟩
      · exact .inl hc
      · exact .inr $ localGaussian_zero_of_inactive (data x l j) (directions B) (hc.imp id And.left) hf)
    (fun l n z hz hn ↦ by
      have hdom := native_parameter_domain hz
      refine currentSource_zero_germ x hN l (hs l) j n z hdom fun h ↦ ?_
      obtain ⟨k,hk⟩ := mem_iUnion.mp h.2
      exact hn k $ sourceCell_subset_outer slots.radius_pos (referenceLength_pos $ l) (clock_pos l n) hk)
end
end
-- === NavierStokes.ActualSignedMeanBinding ===
namespace ActualSignedMeanBinding
open CoordinateAlgebra Complex CurlClassBounds PhysicalParticularWave Real SmoothCovariance PartitionedCovariance ActualInitialization CorrectionInitialization.ActualPrimary ActualPrimaryCovariance BaseChartJets BaseContextAssembly ChartScales PrimaryTargetBounds LabelSumBounds SmoothLoop MeanChartCompatibility ActualPrimaryDynamics ActualSignedStageControls SignedWaveUpdate SignedMeanGain LocalSignedRequest Finset PressureStream StateMomentBalances Matrix
variable {B N0} (L : Label B N0) (n x c u)
abbrev commonMatrix :=
  covariance B N0 L $ nativePoint n x L
def commonTarget :=
  coefficientScale (L, (0 : Fin 2)) n ^ 2 • (actualTarget modulation (nativePoint n x L)).ofLp
open PhysicalSignedWave PrimaryFieldAssembly.SourcePair in
theorem commonTarget_cone
    (hx : x ∈ standardStrip.domain)
    (hm : spatialMask L (nativePoint n x L) ≠ 0) :
    StrictCone (commonMatrix L n x) (commonTarget L n x) := by
  have hbase := sourcePair_strictCone _ _ (spatialMask_carrier L (nativePoint_time n (nativeStrip_time hx) L) hm)
    (nativePoint_reference n hx L hm) $ nativePoint_weight_pos n hx L
  rw [← sourceMatrix_eq] at hbase
  apply (weights_pos_iff _ _).mp
  intro i
  rw [commonTarget, weights_smul_target]
  exact mul_pos (sq_pos_of_pos $ coefficientScale_pos _ n)
    $ hbase.weights_pos i
theorem primary_scalar_common m j :
    amplitude (epsilon h n) m
      (commonMatrix L n x) (commonTarget L n x) j =
      Q n ^ A h * Q (cellBand L) ^ (-A h) * amplitude
        (epsilon h $ cellBand L) m
        (commonMatrix L n x) (actualTarget modulation (nativePoint n x L)).ofLp j := by
  simp [commonTarget, amplitude, amplitudes, PhysicalSignedWave.weights_smul_target, (coefficientScale_pos (L, 0) n).le, rpow_neg (Q_pos _).le]
  unfold coefficientScale PhysicalSignedWave.coefficientScale velocityWeight ratioPower
  have := epsilon_pos h n
  field_simp
def actualRequest :=
  fullRequest standardStrip
    geometry.patch geometry.coord c u
def actualSignedBlock (l : Label B N0 × Fin 2) :=
  (parameters l).tangentBlock standardStrip
    $ actualRequest c u
def signedRatio j :=
  increment (commonMatrix L n x) (commonTarget L n x) (actualRequest c u n (x, 0)) j /
    amplitudes (commonMatrix L n x) (commonTarget L n x) j
theorem actualSignedBlock_fiber (l : Label B N0 × Fin 2)
    (hx : x ∈ standardStrip.domain)
    Y theta i :
    (actualSignedBlock c u l).oscillation n (waveFiber x Y theta) i =
      signedRatio l.1 n x c u l.2 *
        (tangentBlock l).oscillation n (waveFiber x Y theta) i := by
  obtain ⟨L, j⟩ := l
  erw [coefficientBlock_velocity, coefficientBlock_velocity]
  rw [← re_ofReal_mul, ← mul_assoc, ← real_smul, ← Pi.smul_apply]
  congr! 4
  rw [← cutAmplitude.eq_1, cutAmplitude_eq_common j L n ‹_› 0, commonAmplitude, ← tsum_const_smul'', ← tsum_const_smul'']
  apply tsum_congr
  intro k
  change ActualSignedStageControls.cutoff _ k n _ • complexify ((√(epsilon h n) * _ * spatialMask L (nativePoint n x L)) • _) = _
  rw [show √_ * _ * _ =
    signedRatio L n x c u j * amplitude (epsilon h n) (spatialMask L $ nativePoint n x L) (commonMatrix L n x) (commonTarget L n x) j by
      by_cases hm : spatialMask L (nativePoint n x L) = 0
      simp [hm, amplitude]
      have := (commonTarget_cone L n x hx hm).amplitudes_pos j
      unfold signedRatio amplitude
      field_simp
      rfl]
  rw [primary_scalar_common]
  simp [ActualSignedStageControls.cutoff, parameters, fundamental, copyPoint, chartCopyPoint, cutVelocity, rawVelocity, amplitude, smul_smul, commonMatrix, nativePoint, absoluteCopyPoint, nativeSlow_apply, meanChart_apply, absoluteAuxiliary]
  ring_nf
theorem family_requested_cross_tail {P : (Label B N0 × Fin 2) → ℕ → MeanPoint → ℝ} {α δ β η} {c} {u} {f : SignedFamily standardStrip P α δ β η} {a : Assembly f} (hprimary : f.primary = tangentBlock) (htangent : f.tangent = actualSignedBlock c u) (hlabels : a.labels = activeLabels standardRegion B N0) {n}
    (hn : (preparedFor B N0).N + 1 ≤ n) {x : MeanPoint}
    (hx : x ∈ standardStrip.domain) i :
    meanBar (crossTensor f a 0 i.succ) n x =
      requestedStress geometry.patch
        geometry.coord c u n x i := by
  rw [crossTensor, primaryField, tangentField, hprimary, htangent, hlabels, meanBar_symmetricCovariance _ _
    (fieldSum_angularContinuous _ _ fun _ ↦ block_angularContinuous _)
    $ fieldSum_angularContinuous _ _ fun _ ↦ block_angularContinuous _]
  have e (a r b : ℝ) : a * (r * b) + r * a * b = 2 * r * (a * b) := by ring
  simp (disch := grind [viewTangent_cross_zero n hx]) only [fieldSum,
    actualSignedBlock_fiber n x c u _ hx, tangentBlock_represents, tangentPiece_eq_view B N0 n hx, sum_product_diagonal, ← sum_add_distrib, e]
  rw [doubleAverage_sum]
  · rw [← one_mul (requestedStress ..), ← partitionFactor_eq_one B N0 n hx $ physicalScale_tail B N0 hn hx,
      partitionFactor, sum_mul, activeLabels_product, product_eq_sprod, sum_product]
    -- per label: diagonal averages (first goal), then the signed reconstruction of the request
    refine sum_congr rfl fun L hL ↦ .trans (sum_congr rfl fun j _ ↦ ?_) (?_ : ∑ j, 2 * signedRatio L n x c u j *
      amplitude (epsilon h n) (spatialMask L $ nativePoint n x L) (commonMatrix L n x) (commonTarget L n x) j ^ 2 * commonMatrix L n x i j = _)
    · simp_rw [mul_mul_mul_comm _ _ (_ ^ _), doubleAverage_const_mul, viewTangent_diagonal_average n hx L hL, primary_scalar_common]
      ring
    by_cases hm : spatialMask L (nativePoint n x L) = 0
    · simp [amplitude, hm]
    have hcone := commonTarget_cone L n x hx hm
    rw [← one_mulVec (requestedStress _ _ _ _ _ _), ← mul_nonsing_inv _ hcone.det_ne_zero.isUnit, ← mulVec_mulVec, mulVec, dotProduct, mul_sum]
    congr 1 with j
    unfold signedRatio amplitude increment
    simp [mul_pow, sq_sqrt (epsilon_pos h n).le, actualRequest, fullRequest, show standardStrip.epsilon = epsilon h from rfl, mulVec_smul]
    field_simp [ne_of_gt (hcone.amplitudes_pos j), (epsilon_pos h n).ne']
  all_goals
    intros
    simp only [mul_mul_mul_comm _ _ (_ ^ _), angularMean_const_mul]
    cases viewTangent_diagonal_continuous n hx _ ‹_› i
    fun_prop
end ActualSignedMeanBinding
-- === NavierStokes.ActualCycleAssembly ===
namespace ActualCycleAssembly
open CorrectionState ActualGaussianCoverage ActualInitialization ActualPrimary ActualSignedStageControls ActualWaveRegularityData Complex HarmonicResidual HarmonicSourceSupport LabelSumBounds ParticularWaveAssembly PeriodizedWaveBounds ActualCycleParameters ActualPrimaryCovariance Filter.Eventually HarmonicWaveInteraction PeriodizedWaveBounds.CopyData SignedWaveUpdate ActualWaveRegularity PrimaryTargetBounds GaussianTailFlat
variable {B N0}
abbrev Index B N0 := ActualInitialization.Index B N0
def label (_n : ℕ) (l : Index B N0) :=
  signedLabelOf l
theorem supported_of_inputSupport (hN : geometricThreshold ≤ N0) {b : Index B N0 → HarmonicBlock MeanPoint} {G A : Index B N0 → BlockCoefficients MeanPoint} (hs : ∀ l, InputSupportOn ActualInitialization.geometry.domain (labelCarrier l) (b l) (G l) $ A l) (hzero : ∀ l, ZeroMode $ b l) :
    SupportedOscillations slots label physicalWindow absoluteAuxiliary
      standardStrip.domain fun l ↦ (b l).oscillation := by
  intro l n x hx θ i hn
  by_cases hc : x ∈ labelCarrier l n
  · exact ⟨labelCarrier_window hN l n hx hc, geometry_liftedSupport (ActualSignedGeometry.clock_outer_in_slot slots vectors_det outgoing.h_nonneg (ActualPrimaryBounds.label_large l) _) $ (clockWindow _).core_subset_outer $ sourceCell_subset_clock hc.choose_spec.2⟩
  cases hs l
  refine absurd ?_ hn
  simp only [HarmonicBlock.oscillation]
  rw [← ofReal_eq_zero, ← field_realCoefficients, field_expansion]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases j = 0 <;> simp_all [NonzeroSupportedOn, hzero l n i, geometry.strip_subset hx]
section
variable (l : Index B N0)
open HarmonicMeanInteraction in
theorem inputSupport_subBlock {U} {K : ℕ → Set MeanPoint}
    {a b G}
    (ha : InputSupportOn U K a G 0)
    (hb : InputSupportOn U K b 0 0) :
    InputSupportOn U K (subBlock a b) 0 0 := by
  cases ha
  cases hb
  constructor <;> simp_all [subBlock, realCoefficients_sub, NonzeroSupportedOn]
theorem tangent_zeroMode s request :
    ZeroMode $ (parameters l).tangentBlock s request :=
  (coefficientBlock_zero_coefficient _ _ _ _ _).1
section
variable (s : StripData MeanPoint) (request : ℕ → WavePoint → Vec2)
include s request
theorem refined_signed_zero_germs n {x}
    (hx : x.1 ∈ geometry.domain) (hn : x.1 ∉ refinedCarrier l n) :
    let a := (parameters l).copyData s request
    (a.common.amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    ((a.commonCorrected (productStrip s) (parameters l).directions).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.common.pressure n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
    (a.globalGaussian (parameters l).directions n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  apply common_zero_germs_of_native (cutoff_support l) _ _ $ of_forall fun _ ↦ rfl
  intro k _
  have maskZero (hm : mask l k n =ᶠ[𝓝 x] fun _ ↦ 0) :=
    eventually_and.1 $ hm.mono $ (parameters l).raw_zero_of_mask (s := s) request n k
  by_cases hb : x.1 ∈ labelCarrier l n
  by_cases hr : radius x ∈ Icc (leftRadius nominal) (rightRadius nominal)
  right
  exact maskZero $ mask_zero_germ_outside_band l n k hx
      fun hq ↦ hn $ (mem_refinedCarrier_iff l n hx.1).2 ⟨hb, hr, by
        rwa [nativeQ, ← ActualPrimary.nativeSlow_toAbsolute_eq_slowChange l.1 n x.1]⟩
  have hU := fullDomain_open standardRegion
  right
  apply eventually_and.1
  filter_upwards [hU.mem_nhds hx, (radius_smooth.contDiffAt_open hU hx).continuousAt
    $ isClosed_Icc.isOpen_compl.mem_nhds hr] with y hy hny
  exact signed_raw_zero_outside l s request n k hy (hny $ Ioo_subset_Icc_self ·)
  by_cases hs : (fullCopy l n k x).1 ∈ actualSlowCore l.1
  left
  exact zero_germ_of_support
    ((isCompact_Icc.prod isCompact_Icc).isClosed.preimage
      (fullCopy_smooth l n k).continuous.snd)
    (fun y hc ↦ by
      let z := fullCopy l n k y
      change z.2 ∈ sourceCell slots.radius ((phases B N0 0).L l.1) 1
      rcases mul_ne_zero_iff.mp hc with ⟨h1, h2⟩
      have hga : |z.2.2 / (phases B N0 0).L l.1 - 1 / 2| < 1 / 3 :=
        lt_of_not_ge (h2 $ profile_zero ·)
      have hL := (phases B N0 0).L_pos l.1
      use Ioo_subset_Icc_self $ PartitionedCovariance.cutoff_support slots.radius_pos ▸ h1
      constructor
      all_goals nlinarith [abs_lt.1 hga, mul_div_cancel₀ z.2.2 hL.ne']) fun hz ↦ hb ⟨k, hs, hz⟩
  right
  exact maskZero $ zero_germ_of_support
    ((isClosed_tsupport _).preimage
      (fullCopy_smooth l n k).continuous.fst)
    (fun y ↦ spatialMask_native_support l.1 (fullCopy l n k y).1) hs
theorem refined_signed_inputSupport :
    InputSupportOn geometry.domain (refinedCarrier l)
      ((parameters l).exactBlock s request) ((parameters l).gaussianBlock s request).velocity 0 := by
  constructor <;> simp +contextual [NonzeroSupportedOn, PeriodizedSignedParameters.exactBlock, PeriodizedSignedParameters.gaussianBlock, blockOfCoefficients, coefficientBlock, pair_apply, (refined_signed_zero_germs ..).2.1.self_of_nhds, (refined_signed_zero_germs ..).2.2.2.self_of_nhds]
  simp +contextual [commonCorrected, LinearWaveBounds.WaveCoefficients.addAmplitude, (refined_signed_zero_germs ..).2.2.1.self_of_nhds]
theorem tangent_inputSupport :
    InputSupportOn geometry.domain (refinedCarrier l) ((parameters l).tangentBlock s request) 0 0 := by
  constructor <;> simp +contextual [NonzeroSupportedOn, PeriodizedSignedParameters.tangentBlock, blockOfCoefficients, coefficientBlock, pair_apply, (refined_signed_zero_germs ..).1.self_of_nhds, (refined_signed_zero_germs ..).2.2.1.self_of_nhds]
end
end
section
variable {σ κ} {carrier : Index B N0 → ℕ → Set MeanPoint}
    (x : ActualCycleState B N0)
    (H : CycleAnalyticInvariant geometry (commonContext B) tangentBlock envelope carrier σ x)
    (hsig : 1 / 5 ≤ σ)
    (hpart : ∀ i j, UniformWaveClass standardStrip envelope (1/2+σ) $ fun l n z ↦
      ((fixedParameters B N0).particularBlock x l).velocity n i j z)
    (htangent : ∀ i j, UniformWaveClass standardStrip envelope (1/2+σ-κ) $ fun l n z ↦
      ((fixedParameters B N0).signedTangent x l).velocity n i j z)
    (hcurl : ∀ i j, UniformWaveClass standardStrip envelope (1+σ-2*κ) $ fun l n z ↦
      ((fixedParameters B N0).signedCurl x l).velocity n i j z)

open CycleParameters in
def family : SignedFamily standardStrip (envelope (B := B) (N0 := N0))
    (1/2) (17/25) (1/2+σ-κ) $ 1+σ-2*κ := by
  let p := fixedParameters B N0
  let v := x
  let c := commonContext B
  let u := x.state
  have widen {b : HarmonicBlock MeanPoint} {m n : ℕ} (hb : b.BandLimited m)
      (hm : m ≤ n) : b.BandLimited n :=
    ⟨fun q i ↦ (hb.1 q i).mono hm, fun q ↦ (hb.2 q).mono hm⟩
  have hc l := signed_carrier x l
  refine {
    primary := tangentBlock
    old := p.beforeSignedBlock x
    tangent := p.signedTangent x
    curl := p.signedCurl x
    bandwidth := max v.residualBand 1
    primary_band := fun l ↦ widen (coefficientBlock_band ..) $ le_max_right _ _
    old_band := fun l ↦ widen (by
      simpa only [beforeSignedBlock, v, max_self] using addBlock_band
        (H.bands.velocityPressure l) $ p.particularBlock_band x l) $ le_max_left _ _
    tangent_band := fun l ↦ widen (coefficientBlock_band ..) $ le_max_right _ _
    curl_band := fun l ↦ widen (subBlock_band (coefficientBlock_band ..) (coefficientBlock_band ..))
      $ le_max_right _ _
    primary_carrier := fun l ↦ ⟨(H.carrier l).frequency, (H.carrier l).phase, (H.carrier l).angular⟩
    tangent_carrier := fun l ↦ ⟨(hc l).frequency, (hc l).phase, (hc l).angular⟩
    curl_carrier := fun l ↦ ⟨(hc l).frequency, (hc l).phase, (hc l).angular⟩
    old_bounds := fun i j ↦ (H.wave i j).add ((hpart i j).mono_exponent $ by linarith)
    difference_bounds := ?_
    tangent_bounds := htangent
    curl_bounds := hcurl
    angular_ne_zero := H.angular }
  intro i j
  apply ((H.difference i j).add $ (hpart i j).mono_exponent $ by linarith).congr
  intro l n z _
  simp only [beforeSignedBlock, CorrectionStep.addBlock, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply, Pi.add_apply, p]
  ring
theorem inputSupport_mono {U} {K T : ℕ → Set MeanPoint}
    {b G A}
    (hs : InputSupportOn U K b G A) (hKT : ∀ n, K n ⊆ T n) :
    InputSupportOn U T b G A := by
  grind [NonzeroSupportedOn, InputSupportOn]
include H in
theorem old_supported (hN : geometricThreshold ≤ N0)
    (hcarrier : ∀ l n, carrier l n ⊆ labelCarrier l n) :
    SupportedOscillations slots label
      physicalWindow absoluteAuxiliary
      standardStrip.domain (fun l ↦ (x.blocks l).oscillation) :=
  supported_of_inputSupport hN (fun l ↦ inputSupport_mono (H.inputSupport l) $ hcarrier l) H.zeroVelocity
variable (hN : geometricThreshold ≤ N0) (hcarrier : ∀ l n, carrier l n ⊆ labelCarrier l n) (hpartSupport : ∀ l, InputSupportOn geometry.domain (labelCarrier l) ((fixedParameters B N0).particularBlock x l) ((fixedParameters B N0).particularGaussianBlock x l).velocity 0)
include hN hpartSupport in
theorem particular_supported_of_inputSupport :
    SupportedOscillations slots label
      physicalWindow absoluteAuxiliary
      standardStrip.domain
      $ fun l ↦ ((fixedParameters B N0).particularBlock x l).oscillation :=
  supported_of_inputSupport hN hpartSupport $ (fixedParameters B N0).particularBlock_zero x
def assembly :
    SignedMeanGain.Assembly $ family x H hsig hpart htangent hcurl where
  toCovarianceContext := ActualInitialMean.covarianceContext x.labels
  primary_support := ActualInitialMean.tangentBlock_supported B N0
  old_support := by
    intro l n z hz θ i hn
    apply (old_supported x H hN hcarrier).add (particular_supported_of_inputSupport x hN hpartSupport) l n z hz θ i
    change (LabelSumBounds.addBlock (x.blocks l)
      $ (fixedParameters B N0).particularBlock x l).oscillation n (z, θ) i ≠ 0 at hn
    have hcar := (fixedParameters B N0).particular_carrier
      x l
    rwa [addBlock_oscillation _ _
      hcar] at hn
  tangent_support :=
  let s := standardStrip
  let request := (fixedParameters B N0).signedRequest x
  supported_of_inputSupport hN (fun l ↦ inputSupport_mono (tangent_inputSupport l s request) $
    refinedCarrier_subset_broad l) fun l ↦ tangent_zeroMode l s request
  curl_support :=
  let s := standardStrip
  let request := (fixedParameters B N0).signedRequest x
  supported_of_inputSupport hN (fun l ↦ inputSupport_mono
    (inputSupport_subBlock (refined_signed_inputSupport l s request) $ tangent_inputSupport l s request)
    $ refinedCarrier_subset_broad l) fun l ↦ by
        intro n i
        change ((parameters l).exactBlock s request).velocity n i 0 -
          ((parameters l).tangentBlock s request).velocity n i 0 = 0
        rw [PeriodizedSignedParameters.exactBlock_zero, tangent_zeroMode, sub_self]
end
end ActualCycleAssembly
-- === NavierStokes.ActualSignedCommonDynamics ===
namespace ActualSignedCommonDynamics
open CopyAngularInvariance.Invariant PrimaryGeometryAssembly PrimaryResidualClass ErrorHarmonics HarmonicWaveInteraction HarmonicCalculus CorrectionState ActualSignedStageControls ClosedNativeWaveIdentities Complex CopyAngularInvariance CurlClassBounds SignedWaveUpdate UniformHarmonicInteraction PeriodizedWaveBounds ActualSignedOutputBounds ParticularWaveBounds ActualWaveRegularityData
open ActualInitialization (axialDirection_smooth base_bounds envelope operators radialDirection_smooth)
open ActualPrimary
open ActualPrimaryBounds (fullEnvelope_le_one normalFloor_pos strip region)
open HarmonicResidual
variable {B N0}
section
variable (l : SignedLabel B N0) (n)
theorem phase_smooth :
    SmOn ((parameters l).base.phase n) fullStrip.domain :=
  (chart_phase_smooth _ _ n).mono $ piece_domain_positive region
theorem frequency_ne : (parameters l).base.frequency n ≠ 0 :=
  (chartCoefficients_frequency_pos l.2 l.1 n).ne'
theorem angular_ne : (parameters l).angularFrequency n ≠ 0 :=
  angularMode_ne_zero _ _ _
theorem phase_split x θ :
    let b := (parameters l).base
    b.frequency n * b.phase n (x,θ) = b.frequency n * b.phase n (x,0) +
      ((parameters l).angularFrequency n : ℝ) * θ :=
  chartPhase_split l.2 l.1 n x θ
end
open ActualSignedStageControls in
theorem rawJets {x request} {l : SignedLabel B N0} {n k β}
    (hR : RequestJets β request)
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    RawJetsAt ((copies request l).raw k) fullStrip
      (directions B) (cutoff l k) n x := by
  obtain ⟨ha, hp⟩ := raw_coefficients_jets hR
  exact ActualPrimaryDynamics.chart_rawJets region l.2 l.1 n
    (piece_domain_positive region hx) _
    (ha.smoothAt (n,l,k) x ⟨hx,hc⟩)
    (hp.smoothAt (n,l,k) x ⟨hx,hc⟩).diffAt
    (cutoff_local_jets.smoothAt (n,l,k) x ⟨hx,hc⟩)
section
variable (request : ℕ → WavePoint → Vec2) (hangle : ∀ n, Invariant ((0 : MeanPoint), 1) (request n)) (l : SignedLabel B N0)
include hangle l
theorem raw_angles n k :
    AngularDataAt ((copies request l).raw k) (directions B) ((copies request l).cutoff · k) n := by
  let g := chartCoefficients_angular l.2 l.1 n
  refine { g with amplitude := ?_, pressure := ?_, cutoff := ?_ }
  all_goals
    intro x t
    simp only [copies, PeriodizedSignedParameters.copyData, CopyData.raw, parameters,
      coefficients, homogeneousCoefficients, signedVector, signedScalar,
      ActualSignedStageControls.matrix, target, mask, fundamental, normalMotion, action, cutoff,
      projectedPressure, show (directions B).angular = (0, 1) from rfl, CopyChart.copyPoint, Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, hangle n x t,
      (show Invariant (0, 1) ((signedCoefficients l).normal _ _ n) from
        phaseNormal_invariant g.radius g.radial_field (const _) (const _) g.phase.choose_spec) x t, Pi.zero_apply]
open AngularData in
theorem exact_represents :
    let z := (copies request l).commonCorrected fullStrip $ directions B
    ((parameters l).exactBlock strip request).oscillation =
      (fun n x i ↦ (vectorMode ((parameters l).base.frequency n) ((parameters l).base.phase n)
        (z.amplitude n) x i).re) ∧
    ((parameters l).exactBlock strip request).oscillatoryPressure =
      (fun n x ↦ (mode ((parameters l).base.frequency n) ((parameters l).base.phase n)
        (z.pressure n) x).re) :=
  blockOfCoefficients_represents _ _ (fun n ↦ invariant_eq_zeroSlice $ commonCorrected_invariant fullStrip (raw_angles request hangle l n) 0)
    (fun n ↦ invariant_eq_zeroSlice (common_pressure_invariant $ raw_angles request hangle l n :)) $ phase_split l
end
theorem context_radial_smooth B n :
    SmOn (contextFrame (commonContext B) n).radial
      strip.domain :=
  (HarmonicMeanInteraction.slowGeometry
    $ operators B).radial_class.smooth n
section
variable {request : ℕ → WavePoint → Vec2} {β} (hR : RequestJets β request)
include hR
open AngularData in
theorem context_linear_identity
    (hangle : ∀ n, Invariant ((0 : MeanPoint), 1) $ request n)
    (hfrozen : FrozenAlong (directions B).fast request)
    (l : SignedLabel B N0) a
    (hc : SameCarrier a $ (parameters l).exactBlock strip request)
    n x (hx : x.1 ∈ strip.domain) :
    linearBlockField (commonContext B) a
      ((parameters l).exactBlock strip request) n x =
        ((parameters l).goodBlock strip request).oscillation n x +
        ((parameters l).gaussianBlock strip request).oscillation n x := by
  have hb := common_bounds (B := B) (N0 := N0) hR
  have hU' := liftDomain_open strip.isOpen_domain
  let a := copies request l
  trans fun i ↦ ((a.commonCorrected fullStrip $ directions B).harmonicResidual (productStrip strip) (directions B) n x i).re
  · simp [linearBlockField, harmonicResidual_eq_context (c := commonContext B) (s := strip) (a.commonCorrected fullStrip $ directions B) n rfl rfl (by funext x i; fin_cases i <;> rfl), withCarrier_of_same hc, exact_represents request hangle l, LiftedMeanResidual.complexBase_eq]
    exact (LinearWaveResidual.realMap_linearResidual reCLM _ _ _
      hU' (radialDirection_smooth B n) contDiffOn_const (axialDirection_smooth B n) (contDiffOn_mode _ (phase_smooth l n) $ contDiffOn_pi.mp (hb.corrected.smooth l n) ·)
      ((contDiffOn_mode _ (phase_smooth l n) (hb.pressure.smooth l n)).contDiffAt_open hU' hx).diffAt hx).symm
  let g := raw_angles request hangle l
  have hrep {u}
      (hu : ∀ m, Invariant _ $ u m) :=
    (blockOfCoefficients_represents {(parameters l).base with amplitude := u, pressure := 0} _
      (invariant_eq_zeroSlice $ hu ·) (fun _ _ _ ↦ rfl) $ phase_split l).1
  simpa [show ((parameters l).goodBlock strip request).oscillation = _ from hrep $ globalGood_invariant fullStrip g, show ((parameters l).gaussianBlock strip request).oscillation = _ from hrep fun n ↦ globalGaussian_invariant (g n) $ const _, add_mul, show a.source = 0 from rfl] using!
    congrArg (fun v i ↦ (v i).re) $ a.common_cancellation _ (cutoff_support l) fullStrip _
    (fun m k y hy _ ↦ by
      rcases phaseCell_or_raw_zero request l m k hy with hc | he
      exact (rawJets hR hy hc).cancellation (g m k) _ (by erw [raw_principal_zero hR hfrozen hy hc, zero_add, smul_zero])
      exact cancellation_of_exterior_germ a _ _ $ he.imp_right fun h ↦ ⟨h.1, h.2, .of_forall fun _ ↦ rfl⟩) n hx
theorem full_divergence_zero
    (hangle : ∀ n, Invariant ((0 : MeanPoint), 1) $ request n)
    (l : SignedLabel B N0) n x (hx : x.1 ∈ strip.domain) :
    cylindricalDivergence ((commonContext B).radius ·.1)
      (radialDirection (commonContext B) n) angularDirection
      (axialDirection (commonContext B) n)
      (fun q i ↦ (((parameters l).exactBlock strip request).oscillation n q i : ℂ)) x = 0 := by
  erw [(exact_represents request hangle l).1,
    show radialDirection _ n = _ from (directions_radial _ _).symm,
    show axialDirection _ n = _ from (directions_axial (s := strip) rfl).symm,
    divergence_map realProjection _ _ _ _ fun i ↦ ((contDiffOn_mode _ (phase_smooth l n) $ (contDiffOn_pi.mp ((common_bounds hR).corrected.smooth l n) i)).contDiffAt_open fullStrip.isOpen_domain hx).diffAt]
  exact map_zero realProjection ▸ congrArg realProjection ((copies request l).common_divergence_zero _ (cutoff_support l) _ _
    (fun m k y hy _ ↦ by
      rcases phaseCell_or_localized_zero request l m k hy with hc | hz
      exact native_divergence_zero_at m k y (rawJets hR hy hc)
          (frequency_ne l m) $ raw_tangent_germ request hy hc
      exact waveDivergence_of_zero_germ _ _ (waveOffSupport _ _ _ hz.1).2) n hx)
theorem coefficients_full_smooth (l : SignedLabel B N0) n i :
    SmoothCoefficients ActualInitialization.geometry.domain
      $ ((parameters l).exactBlock strip request).velocity n i := by
  apply smooth_conjugatePair
  exact smooth_zeroSection $ contDiffOn_pi.mp (particular_corrected_smooth l _ rfl rfl (((common_bounds hR).amplitude.each l).mono_weight fun _ _ _ ↦ by bound [fullEnvelope_le_one l]) (fun n _ hz hr ↦ (signed_common_raw_zero_outside l request n hz hr).1) n) i
section
variable (hangle : ∀ n, Invariant ((0 : MeanPoint), 1) $ request n)
include hangle
theorem modeSolenoidal
    (l : SignedLabel B N0) :
    ModeSolenoidal strip (commonContext B)
      ((parameters l).exactBlock strip request) := by
  apply modeSolenoidal_of_full
  · intro n
    exact smooth_zeroSection $ phase_smooth l n
  exact angular_ne l
  · intro n i j
    exact (coefficients_full_smooth hR l n i j).mono
      ActualInitialization.geometry.strip_subset
  exact full_divergence_zero hR hangle l
theorem linearGood_bounds
    (hfrozen : FrozenAlong (directions B).fast request)
    (a : SignedLabel B N0 → HarmonicBlock MeanPoint)
    (hc : ∀ l, SameCarrier (a l) $ (parameters l).exactBlock strip request) :
    UniformVelocity strip
      (envelope) (β + 1 - 3 * ChartScales.kappa)
      (fun l ↦ linearGoodBlock (commonContext B)
        (a l) ((parameters l).exactBlock strip request)
        ((parameters l).gaussianBlock strip request).velocity) := by
  let z : SignedLabel B N0 → HarmonicBlock MeanPoint := fun l ↦
    zeroBlock (a l).frequency (a l).phase (a l).angularFrequency 0
  have hb := block_bounds (B := B) (N0 := N0) hR
  have he := linearGoodBlock_cancel_uniform (P := envelope) (commonContext B) a _ z
    (fun l ↦ (parameters l).goodBlock strip request)
    (fun l ↦ ((parameters l).gaussianBlock strip request).velocity)
    (context_radial_smooth B) (fun _ ↦ contDiffOn_const) (base_bounds B).smooth
    (fun l n i j ↦ (coefficients_full_smooth hR l n i j).mono
      ActualInitialization.geometry.strip_subset)
    (fun l n j ↦ ((hb.2.1 j).each l).smooth n)
    (fun l n ↦ (hc l).phase ▸ smooth_zeroSection (phase_smooth l n)) (fun l n ↦ (hc l).angular ▸ angular_ne l n)
    (fun l n i j x ↦ by by_cases hj : j = 0; all_goals simp [z, zeroBlock, constantCoefficient, hj])
    (fun _ ↦ coefficientBlock_symmetric) (fun i j _ ↦ hb.2.2.2 i j) ?_
  · intro i j hj
    simpa [z, zeroBlock, constantCoefficient, hj] using he i j hj
  intro l n x hx θ i
  have hgc : SameCarrier (a l) $ (parameters l).goodBlock strip request := { hc l with }
  have hec : SameCarrier (a l) $ (parameters l).gaussianBlock strip request := { hc l with }
  have hh := congrFun (context_linear_identity hR hangle hfrozen l (a l) (hc l) n (x,θ) hx) i
  rw [withCarrier_of_same hgc]
  simp_all [z, withCarrier, zeroBlock, HarmonicBlock.oscillation, hec.frequency, hec.phase, hec.angular]
end
end
end ActualSignedCommonDynamics
-- === NavierStokes.ActualSignedGaussian ===
namespace ActualSignedGaussian
open ActualSignedStageControls ActualInitialExcluded GaussianTailFlat Real Filter.Eventually SignedWaveUpdate
open CorrectionInitialization.ActualPrimary (slots h phases)
open ActualPrimaryBounds (actual_local_inputs envelope_copy strip)
open PartitionedCovariance (cutoff)
variable {B N0 x}
section
variable (request : ℕ → WavePoint → Vec2) (l : SignedLabel B N0)
def copies :=
  (parameters l).copyData strip request
def localGaussian n k :=
  (copies request l).localGaussian (directions B) n k
def transverse k n
    x :=
  cutoff slots.radius (fullCopy l n k x).2.1
open HarmonicCalculus in
theorem localGaussian_zero_plateau n k (hm : |nativeTime l n k x - 1 / 2| < 1 / 5) :
    localGaussian request l n k =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [along_germ (show cutoff l k n =ᶠ[𝓝 x] transverse l k n by
      filter_upwards [(profile_eventually_one hm).comp_tendsto (nativeTime_smooth l n k).continuous.continuousAt] with y hy
      simp_all [ActualSignedStageControls.cutoff, ActualPrimary.gaussian, transverse, nativeTime]) $ (directions B).fastField n] with y hy
  change along _ (cutoff l k n) y • _ + _ • 0 = 0
  simp [hy.trans $ ActualPrimaryDynamics.along_copy _ _ _ _
    (cutoff _ ·.2.1) (hasDerivAt_const _ (transverse ..))
    ((SquaredPartition.gridMask_smooth slots.radius 0).comp
    (fullCopy_smooth ..).snd.fst).contDiffAt.diffAt]
theorem envelope_gaussian n k (hc : x ∈ phaseCell l n k) :
    envelope l n x ≤ exp (-gaussianRate B N0 *
      (nativeTime l n k x - 1 / 2)^2 * (phases B N0 0).L l.1) :=
  (envelope_copy l n hc.1.1.1 hc.1.1.2.2).trans_le $ by simpa using! nativeEnvelope_gaussian l hc.1.1.2.2.2
def globalGaussian :=
  (copies request l).globalGaussian $ directions B
end
section
variable {σ}
open LabelSumBounds
open LocalizedGaussianBounds in
theorem globalGaussian_all_gains {σ}
    {request}
    (hR : RequestJets σ request) β :
    UniformClass fullStrip
      (fun _ _ x ↦ sqrt $ fullStrip.zeta x) β
      (globalGaussian (B := B) (N0 := N0) request) := by
  have ha := (raw_coefficients_jets (B := B) (N0 := N0) hR).1
  refine uniform_globalGaussian_class
    _ _ cutoff_support _ (ActualGaussianCoverage.indexed_gaussian_weighted_all_gains
    (indexedCutoffError_wave_class _
    cutoff_local_jets
    (actual_local_inputs (N0 := N0)).fast_scale
    ha (WeightedJets.zero ha.weight_nonneg)) (h := h) rfl _
    _
    gaussianLengthLower gaussianLengthLower_pos (fun _ i _ hi ↦ gaussianLength_near _ _ hi.1.1.1)
    (gaussianRate_pos B N0) (fun n i _ _ hi ↦ envelope_gaussian _ n _ hi)
    (fun n i _ _ _ hm ↦ localGaussian_zero_plateau request _ n _ hm) β) (fun _ _ _ _ ↦ sqrt_nonneg _) ?_
    fun _ _ _ _ _ ↦ .rfl
  intro l n i x hx _
  exact (ActualSignedOutputBounds.phaseCell_or_raw_zero request l n i hx).imp id fun he ↦
    localGaussian_zero_of_inactive _ _ (he.imp id And.left) .rfl
theorem gaussianBlock_jets {request}
    (hR : RequestJets σ request) β i j :
    UniformClass strip
      (fun _ _ x ↦ sqrt $ strip.zeta x) β
      (fun l : SignedLabel B N0 ↦ fun n x ↦
        ((parameters l).gaussianBlock strip request).velocity n i j x) :=
  WeightedJets.conjugatePair
    (((globalGaussian_all_gains hR β).precomp_linear zeroSection).clm $ ContinuousLinearMap.proj i) 1 j
end
end ActualSignedGaussian
-- === NavierStokes.ActualParticularCycleData ===
open ActualCycleAssembly ActualCycleCoherence ActualWaveRegularity ContDiffOn WaveStateRegularity
namespace ActualParticularCycleData
open CorrectionState ActualCycleParameters ActualParticularStageControls ActualWaveRegularityData Real ChartScales HarmonicWaveInteraction HarmonicResidual LabelSumBounds ParticularWaveAssembly PrimaryTargetBounds HarmonicSourceSupport HarmonicMeanInteraction LocalRankDefect VariableGaugeMean ActualInitialization ActualPrimary TorusAverages ActualParticularCoherence ActualSignedCommonDynamics ActualWaveCoefficientPeriodicity GaugeDebtIncrement GaugeMomentBalances Finset CycleParameters
variable {z : WavePoint} {B N0 : ℕ}
abbrev Index B N0 := ActualInitialization.Index B N0
abbrev parameters B N0 := fixedParameters B N0
section
variable (x : ActualCycleState B N0)
abbrev block :=
  (parameters B N0).particularBlock x
abbrev gaussianBlock :=
  (parameters B N0).particularGaussianBlock x
end
abbrev postParticular (x : ActualCycleState B N0) :=
  (parameters B N0).afterParticular x
abbrev MeanGain {B N0} (x : ActualCycleState B N0) σ :=
  WaveStageGain geometry (commonContext B) x.state (postParticular x) $ 1+σ-kappa
variable {x : ActualCycleState B N0}
theorem postParticular_reconstructed :
    reconstructState commonGauge (commonContext B)
      (postParticular x) = postParticular x :=
  reconstructState_idempotent _ _ _
variable {σ : ℝ} (H : ActualCyclePreservation.Invariant σ x)
section
include H
theorem native_common_boundary (l : Index B N0) j n (hz : z ∈ fullDomain standardRegion) (hr : radius z ∉ Ioo (leftRadius nominal) (rightRadius nominal)) :
    (data x l j).common.amplitude n z = 0 ∧ (data x l j).common.pressure n z = 0 ∧
      (data x l j).globalGaussian (canonicalParameters l).directions n z = 0 :=
  common_zero_on_fiber x l j n z fun Y ↦ by
    have hell := lpos standardRegion _ hz
    let line := fun r : ℝ ↦ ((r, z.1.1.2), Y)
    have hU := positiveDomain_open standardRegion.isOpen
    apply (show EqOn (copySource x j l n ∘ line) 0 (Icc _ _)ᶜ from
      fun r hr ↦ (residualSource_zero_germ_on _ _ (x := line r)
            geometry.domain_open (refinedCarrier_closed l)
            (H.inputSupport l) j hz fun hc ↦ hr (((mem_refinedCarrier_iff l n (by exact hz.1)).mp hc).2.1.imp
              (le_div_iff₀' hell).mp (div_le_iff₀' hell).mp)).self_of_nhds).closure
      ((geometry.domain_open.contDiffOn_iff.mpr fun y hy ↦
        if hr : 0 < y.1.1 then (contDiffOn_pi' fun i ↦ LabelData.waveResidualCoefficients_smooth
          hU ⟨contDiffOn_fst.fst, fun z hz ↦ hz.1.ne', contDiffOn_const.add $ (contDiffOn_const.mul H.primitives.operators.regular.radialProfile).smul contDiffOn_const, contDiffOn_const, contDiffOn_const⟩ _ _ (tripleField_smooth H.primitives.base.smooth n) (tripleField_smooth (smoothTriple_mono H.primitives.mean.regular.smooth inter_subset_right) n) _ ⟨phase_smooth_positive l n, fun i ↦ .realCoefficients fun k ↦ (H.coefficientSmooth l n i k).mono inter_subset_right, .realCoefficients fun k ↦ (H.pressureCoefficientSmooth l n k).mono inter_subset_right⟩ (fun i k ↦ (H.gaussianCoefficientSmooth l n i k).mono inter_subset_right) (fun _ _ ↦ contDiffOn_const) i j).contDiffAt
          $ hU.mem_nhds ⟨hr, hy⟩
        else contDiffAt_const.congr_of_eventuallyEq $ residualSource_zero_germ_on _ _
          geometry.domain_open (refinedCarrier_closed l) (H.inputSupport l) j hy
          (hr $ core_radius_pos l n hy ·)).continuousOn.comp_continuous (by fun_prop) fun _ ↦ hz) continuous_const
    rw [closure_compl, interior_Icc]
    exact fun hm ↦ hr (hm.imp (lt_div_iff₀' hell).mpr (div_lt_iff₀' hell).mpr)
theorem native_source_class {j} (hj : j ≠ 0) :
    CopySourceClass x j (1/2+σ) :=
  current_source_class _ H.residual j hj
end
include H in
theorem native_common_class (hN : geometricThreshold ≤ N0) (l : Index B N0) (j : ℤ) (hj : j ≠ 0) :
    let w (_ : ℕ) z := sqrt (fullStrip.zeta z)
    MemClass fullStrip w (1/2+σ) (data x l j).common.amplitude ∧
    MemClass fullStrip w (1/2+σ+1/2) (data x l j).common.pressure := by
  have hb := common_bounds _ H.inputSupport hN j hj $ native_source_class H hj
  refine ⟨(hb.amplitude.each l).mono_weight ?_, (hb.pressure.each l).mono_weight ?_⟩
  all_goals exact fun n z _ ↦ mul_le_of_le_one_right (sqrt_nonneg _) $ envelope_le_one ..
section
include H
variable (hN : geometricThreshold ≤ N0) (l : Index B N0) (n : ℕ) (i)
include hN
theorem coefficients_smooth :
    SmoothCoefficients geometry.domain $ (block x l).velocity n i :=
  smooth_sum_conjugatePair _ fun j hj ↦ contDiffOn_pi.mp (smooth_zeroSection $ particular_corrected_smooth l _
    (data_phase l j) rfl (native_common_class H hN l j (by simp_all)).1
    (fun n _ hz hr ↦ (native_common_boundary H l j n hz hr).1) n) i
theorem pressure_coefficients_smooth :
    SmoothCoefficients geometry.domain $ (block x l).pressure n :=
  smooth_sum_conjugatePair _ fun j hj ↦ smooth_zeroSection $ full_regular_of_class
    (native_common_class H hN l j (by simp_all)).2
    (fun n _ hz hr ↦ (native_common_boundary H l j n hz hr).2.1) n
end

section
variable (hN : geometricThreshold ≤ N0)
include H hN
theorem amplitude_bounds i j :
    UniformWaveClass strip envelope
      (1/2+σ) fun l n z ↦ (block x l).velocity n i j z :=
  (assembled_bounds _ H.inputSupport hN H.residual _).1 i j
theorem block_inputSupport (l : Index B N0) :
    InputSupportOn geometry.domain (refinedCarrier l)
      (block x l) (gaussianBlock x l).velocity 0 := by
  apply assembledBlock_inputSupport
  all_goals intro j _ n y hy hn
  all_goals obtain ⟨-, h1, h2, h3⟩ := off_carrier_germs x hN l (H.inputSupport l) j n (z := zeroSection y) hy hn
  exacts [h1.eq_of_nhds, h2.eq_of_nhds, h3.eq_of_nhds]
open ActualPrimaryCovariance SignedMeanGain in
theorem particular_covariance (hsigq : 1/5 ≤ σ) :
    TensorClass standardStrip (1+σ)
      $ covarianceIncrement x.state.oscillation $
        (parameters B N0).particularVelocity x := by
  rw [funext₃ H.representation.velocity, ← show 1/2+(1/2+σ) = 1+σ by ring]
  exact (ActualInitialMean.covarianceContext x.labels).increment (by linarith)
    H.bands.velocityPressure ((parameters B N0).particularBlock_band x)
    (fun _ ↦ ⟨rfl, rfl, rfl⟩) H.wave (amplitude_bounds H hN)
    H.angular (old_supported x H hN refinedCarrier_subset_broad) $ particular_supported_of_inputSupport x hN
    fun l ↦ inputSupport_mono (block_inputSupport H hN l) $ refinedCarrier_subset_broad l
theorem solenoidal
    (l : Index B N0) : ModeSolenoidal strip
      (commonContext B) $ block x l :=
  cycle_modeSolenoidal H.inputSupport hN _ (fun _ ↦ native_source_class H ∘ ne_of_mem_erase) l
end
theorem supported_block_regular (l : Index B N0) b
    (hp : b.phase = (tangentBlock l).phase)
    (hs : ∀ n i, SmoothCoefficients geometry.domain $ b.velocity n i)
    (hc : ∀ n, Ordered l n → ∀ k i j, TranslationOn geometry.domain (pointDeck k) (b.velocity n i j))
    (hb : ∀ n i, NonzeroSupportedOn geometry.domain (refinedCarrier l n)
      $ realCoefficients $ b.velocity n i)
    (h0 : ZeroMode b) : AngularSmooth geometry.domain b.oscillation ∧
      OscillationPeriodic standardRegion.carrier b.oscillation ∧
      WaveSupport standardRegion (leftRadius nominal) (rightRadius nominal) b.oscillation := by
  have hz0 n i {y} (hy : y ∈ geometry.domain)
      (hout : y ∉ refinedCarrier l n) θ : b.oscillation n (y, θ) i = 0 := by
    rw [HarmonicBlock.oscillation, ← Complex.ofReal_eq_zero, ← field_realCoefficients, field_expansion]
    exact sum_eq_zero fun j _ ↦ by by_cases j = 0; all_goals simp_all [NonzeroSupportedOn, ZeroMode]
  refine ⟨?_, ?_, ?_⟩
  · intro n i z hz
    apply ContDiffAt.contDiffWithinAt
    by_cases hr : 0 < z.1.1.1
    · exact (Complex.reCLM.contDiff.comp_contDiffOn $ field_smoothOn
        (fun j ↦ (hs n i j).mono inter_subset_right) (hp.symm ▸ phase_smooth_positive l n) _ _).contDiffAt
        $ (liftDomain_open $ positiveDomain_open standardRegion.isOpen).mem_nhds
          ⟨hr, hz⟩
    apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [((geometry.domain_open.inter (refinedCarrier_closed l n).isOpen_compl).preimage
      continuous_fst).mem_nhds $ ⟨hz, (hr $ core_radius_pos l n hz ·)⟩] with y hy
    exact hz0 n i hy.1 hy.2 y.2
  · intro n R t ht θ Y k
    let z := ((R, t), Y)
    have hz' : (z + pointDeck k).slowPair ∈ standardRegion.carrier := by
      simpa [pointDeck] using ht
    simp only [show ((R, t), Y + latticePoint k) = z + pointDeck k by simp [pointDeck, z]]
    funext i
    by_cases hn : Ordered l n
    · have hphase : b.phase n (z + pointDeck k) = b.phase n z :=
        hp ▸ fullSection_translation
          (fun y _ ↦ phase_deck l n hn y trivial) z ht
      simp only [HarmonicBlock.oscillation, field_expansion, hphase, fun j ↦ hc n hn k i j z ht]
      rfl
    rw [hz0 n i hz' (hn $ core_ordered l n hz' ·) θ,
        hz0 n i ht (hn $ core_ordered l n ht ·) θ]
  intro n θ i y hy hn
  have hq := lpos standardRegion _ hy
  exact ((mem_refinedCarrier_iff l n $ standardRegion.time_pos _ hy).mp $ by_contra fun h ↦ hn $ hz0 n i hy h θ).2.1.imp
    (le_div_iff₀' hq).mp (div_le_iff₀' hq).mp
section
include H
theorem cycle_fields_regular (T : ActualCyclePeriodicity.Periodic x) :
    AngularSmooth geometry.domain x.state.oscillation ∧
      OscillationPeriodic standardRegion.carrier x.state.oscillation :=
  funext₃ H.representation.velocity ▸ (finite_regular _ _ fun l ↦ supported_block_regular l _
    (H.carrier l).phase.symm (H.coefficientSmooth l)
    (fun n hn k ↦ (T l n hn k).1) (H.inputSupport l).velocity $ H.zeroVelocity l).imp_right And.left
section
variable (hN : geometricThreshold ≤ N0)
include hN
theorem particular_pressure_bounds : ∀ j, UniformWaveClass strip
    envelope (1+σ) fun l n z ↦ (block x l).pressure n j z :=
  fun j ↦ ((assembled_bounds _ H.inputSupport hN H.residual _).2.1 j).mono_exponent $ by linarith
theorem particular_gaussian_smooth : ∀ l n i, SmoothCoefficients geometry.domain
    $ (gaussianBlock x l).velocity n i :=
  fun l n i ↦ smooth_sum_conjugatePair _ fun j hj ↦ contDiffOn_pi.mp
    (smooth_zeroSection $ full_regular_of_class ((globalGaussian_all_gains _ H.inputSupport hN j
      (by simp_all) (native_source_class H (by simp_all)) 0).each l)
    (fun n _ hz hr ↦ (native_common_boundary H l j n hz hr).2.2) n) i
theorem particular_gaussian_bounds : ∀ β i j, UniformClass strip
    (fun _ _ z ↦ sqrt $ strip.zeta z) β
    $ fun l n z ↦ (gaussianBlock x l).velocity n i j z :=
  fun β i m ↦ (WeightedJets.sum (modes x.residualBand) (by simp) fun j hj ↦ (((globalGaussian_all_gains _ H.inputSupport hN j (by simp_all)
    (native_source_class H (by simp_all)) β).precomp_linear zeroSection).clm $ .proj i).conjugatePair j m).congr_values fun _ _ ↦ by simp [particularGaussianBlock, ParticularParameters.gaussianBlock, assembledBlock, AddMonoidAlgebra.coeff_sum]; rfl
theorem particular_linear_bounds : ∀ i j, j ≠ 0 → UniformWaveClass strip
    envelope (1+σ-3*kappa)
    (fun l n z ↦
      (residualBlock (commonContext B) x.state
        (x.blocks l) (x.gaussian l)
        $ 0).velocity n i j z +
      (linearGoodBlock (commonContext B)
        (x.blocks l) (block x l) (gaussianBlock x l).velocity).velocity n i j z) := by
  apply linearGoodBlock_cancel_uniform (good := outputGood x x.residualBand)
  exact context_radial_smooth B
  fun_prop
  exact (base_bounds B).smooth
  intro l n i j
  exact (amplitude_bounds H hN i j).smooth l n
  intro l n j
  exact (particular_pressure_bounds H hN j).smooth l n
  exact H.phase
  exact H.angular
  exact fun _ ↦ residualBlock_conjugate _ _ _ _ _
  exact fun _ ↦ (assembledBlock_real ..).1
  exact fun i j _ ↦ ((assembled_bounds _ H.inputSupport hN H.residual _).2.2 i j).mono_exponent $ by linarith
  intro l n z hz θ
  exact congrFun (cycle_context_linear_cancellation H.inputSupport hN _ (fun j hj ↦ native_source_class H (by simp_all)) l (H.sourceBand l) n (z, θ) hz)
end
end
end ActualParticularCycleData
-- === NavierStokes.ActualCurrentParticularPhysical ===
open ActualMeanPotentialRealization PhysicalWaveSum
namespace ActualCurrentParticularPhysical
open HarmonicCalculus ChartScales CorrectionInitialization.ActualPrimary CylindricalResidual ParticularWaveAssembly PhysicalCurlCovariance PhysicalParticularWave PhysicalResidualBridge PolarCharts Real ActualCycleParameters ActualParticularCycleData CommonWindow
open ActualParticularStageControls (data data_phase)
open PhysicalPolarChart (chart_radius_pos rotationMap rotationMap_chart)
open ActualWaveRegularityData (positiveDomain_open positiveDomain_chart full_regular_of_class particular_normal_eq particular_normal_smooth particular_phase_smooth full_wave_smooth strip_domain_eq wave_zero_at)
open PhysicalGraphBounds CopyAngularInvariance
variable {a : ℝ} {w : SpaceTime}
abbrev Label B N0 := ActualParticularStageControls.Label B N0
abbrev actualBandGraph n := commonGraph (Q n) h (index h n)
abbrev NativeFullTurn {E : Type*} (f : WavePoint → E) :=
  ∀ z, f (z + (2 * Real.pi) • ((0, 1) : WavePoint)) = f z

abbrev ModePeriodic (f : WavePoint → ComplexVector) (g : WavePoint → ℂ) :=
  NativeFullTurn f ∧ NativeFullTurn g

variable {B N0 : ℕ}
variable (x : ActualCycleState B N0) (l : Label B N0) (j : ℤ)
def nativePoint (n : ℕ) (w : SpaceTime) : WavePoint :=
  let p := radialProjection w
  (PhysicalMeanJetBounds.graph h n w, (Complex.mk p.1 p.2).arg)

open ActualPrimary in
def physicalMode (n : ℕ) (f : WavePoint → ComplexVector) (g : WavePoint → ℂ) (w : SpaceTime) : Space × ℝ :=
  let z := nativePoint n w
  (rotationMap (radialProjection w) (realVector (Q n ^ (-h) • f z)),
    Q n ^ (-(2 * CoordinateAlgebra.A h)) * (g z).re)

abbrev physicalPotentialMode n f w :=
  (physicalMode n f 0 w).1

abbrev localMode n w :=
  physicalMode n (copyPotential x l j n) (copyPressure x l j n) w
open PhysicalMeanJetBounds in
theorem nativePoint_chart_eq {E} {f : WavePoint → E} {n}
    (hf : NativeFullTurn f) (ha : 0 < a) i (hw : w ∈ cartesianDomain a i) :
    f (nativePoint n w) = f ((actualBandGraph n).map (polarCoordinates a i w)) := by
  rw [wavePoint_eq_graph ha h n hw]
  have ht : Periodic (fun θ ↦ f (graph h n w, θ)) (2 * Real.pi) :=
    fun θ ↦ by simpa using hf (graph h n w, θ)
  let p := polarInput a i w
  have hr : 0 < p.1 := by
    simpa only [p, polarCoordinates, AxisymmetricResidual.pack_zero] using
      (polarCoordinates_valid ha hw).1
  change ht.lift ((Complex.mk _ _).arg : Real.Angle) = ht.lift (p.2 : Real.Angle)
  apply congrArg ht.lift
  rw [← polar_chart ha i hw]
  change ((Complex.mk (polar p).1 (polar p).2).arg : Real.Angle) = p.2
  rw [show Complex.mk (polar p).1 (polar p).2 =
      (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) by
    apply Complex.ext <;> simp [polar, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re]]
  exact Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr (p.2 : Real.Angle)
open Invariant ActualParticularStageControls ActualInitialization ClosedNativeWaveIdentities.AngularData ActualSignedCoherence in
theorem nativeMode_periodic n : ModePeriodic (copyPotential x l j n) (copyPressure x l j n) := by
  have hf : j * (carrier h n : ℝ) * (angularMode l n / ChartScales.carrier h n) = ↑(j * angularMode l n) := by
    push_cast
    field_simp [(carrier_pos n).ne']
  have ha := native_angular x l j n
  exact ⟨vectorPotential_fullTurn (ha 0).radius (ha 0).radial_field
      (const _) (const _) (data_phase l j ▸ phase_angular_affine l n)
      (tsum_invariant fun i ↦ (ha i).cutoff.map₂ (ha i).amplitude (· • ·)) hf,
    fun _ ↦ mode_fullTurn (data_phase l j ▸ phase_angular_affine l n)
      (common_pressure_invariant ha) hf _⟩

abbrev nativeDomain := fullDomain standardRegion
theorem nativeDomain_open : IsOpen nativeDomain :=
  fullDomain_open standardRegion
/-- Curl of the periodic native potential in a smooth physical chart. -/
theorem physicalPotentialMode_curl {n} {f}
    (hf : NativeFullTurn f)
    (ha : 0 < a) i {z} (hz : z ∈ validCylindrical a i)
    (hs : SmAt f ((actualBandGraph n).map z)) k :
    let G := actualBandGraph n
    frame (-(z.2 1)) (SpatialCurl.spatialCurl (physicalPotentialMode n f) (cartesianCylinder z)) k =
      Q n ^ (-CoordinateAlgebra.A h) *
        (CurlClassBounds.cylindricalCurl ScaledGraph.radius G.radial HarmonicResidual.angularDirection G.axial
          f (G.map z) k).re := by
  intro G
  let F := fun y ↦ realVector (Q n ^ (-h) • f (G.map y))
  have hg : physicalPotentialMode n f =ᶠ[𝓝 (cartesianCylinder z)] CyclePhysicalPrefixes.polarVelocityMap a i F := by
    filter_upwards [(cartesianDomain_open a i).mem_nhds $ by simpa [cartesianDomain, CylindricalResidual.chart, polar, radialProjection] using hz.2.2] with y hy
    simp only [physicalPotentialMode, physicalMode, nativePoint_chart_eq hf ha i hy, rotationMap_chart ha hy]
    rfl
  rw [SolenoidalDiagonal.spatialCurl_eq_of_eventuallyEq hg, ← commonGraph_curlScale (Q_pos n) h (index h n)]
  simpa [mul_left_comm, mul_assoc] using
    curl_polar_readout ha i G
      (rpow_pos_of_pos (Q_pos n) _) hz (contDiffAt_pi.mp hs)
      (Complex.reCLM.comp $ .mul ℝ ℂ ↑(Q n ^ (-h))) (w := F) (fun _ _ ↦ realVector_apply _ _) k
theorem native_smooth_of_invariant {x} {σ} (H : ActualCyclePreservation.Invariant σ x) (hN : geometricThreshold ≤ N0) (l : ActualInitialization.Index B N0) {j} (hj : j ≠ 0) n :
    SmOn (copyPotential x l j n)
      nativeDomain ∧
    SmOn (copyPressure x l j n) nativeDomain := by
  have hphi0 := data_phase (x := x) l j
  have hz m z := native_common_boundary (z := z) H l j m
  have hphase := particular_phase_smooth l _ hphi0 n
  have hc := native_common_class H hN l j hj
  refine full_wave_smooth (contDiffOn_pi.mpr fun i ↦ contDiffOn_mode _ hphase (contDiffOn_pi.mp ((particular_normal_smooth l _ hphi0 rfl hc.1
      (hz · · · · |>.1) n).const_smul (CurlClassBounds.inverseCarrier $ (data x l j).freq n)) i))
    (contDiffOn_mode _ hphase ((full_regular_of_class hc.2
    (hz · · · · |>.2.1) n).mono inter_subset_left)) ?_
  intro z hm hr
  obtain ⟨ha, hp, _⟩ := hz n z hm (hr $ Ioo_subset_Icc_self ·)
  exact wave_zero_at _ _ _ ha hp
abbrev nativeModeFields (x : ActualCycleState B N0) (l : Label B N0) (j : ℤ) (n : ℕ) :
    CyclePhysicalPrefixes.NativeFields :=
  (fun y i ↦ (nativeVelocity x l j n y i).re,
    fun y ↦ (copyPressure x l j n y).re)

theorem sum_nativeModeFields (x : ActualCycleState B N0) (l : Label B N0) n :
    let b := (fixedParameters B N0).particularBlock x l
    (∑ j ∈ modes x.residualBand, nativeModeFields x l j n) = (b.oscillation n, b.oscillatoryPressure n) := by
  intro b
  rw [show b = ActualParticularStageControls.outputBlock x _ l from rfl]
  ext
  all_goals simp [update_represents, Prod.fst_sum, Prod.snd_sum]

open ActualParticularStageControls CurlClassBounds LocalizedCurlRealization in
theorem nativePotential_curl_of_invariant
    {x} {σ}
    (H : ActualCyclePreservation.Invariant σ x) (hN : geometricThreshold ≤ N0)
    (l : ActualInitialization.Index B N0) j (hj : j ≠ 0) n
    {z} (hz : z ∈ ActualWaveRegularityData.positiveDomain) :
    CurlClassBounds.cylindricalCurl ScaledGraph.radius (commonGraph (Q n) h (index h n)).radial
      HarmonicResidual.angularDirection (commonGraph (Q n) h (index h n)).axial (copyPotential x l j n) z =
      nativeVelocity x l j n z := by
  rw [← chart_radial B n, ← chart_axial B n standardRegion]
  have hphase := data_phase (x := x) l j
  have hzero m w hm hr := (native_common_boundary (z := w) H l j m hm hr).1
  have hpos := positiveDomain_open.mem_nhds hz
  exact cylindricalCurl_vectorPotential_of_differentiable (frequency_ne l j hj n)
    ((particular_phase_smooth l _ hphase n).contDiffAt hpos).diffAt
    (differentiableAt_pi.1 ((particular_normal_smooth l _ hphase rfl
      (native_common_class H hN l j hj).1 hzero n).contDiffAt hpos).diffAt)
    (show (data ..).background.normal fullStrip _ n z ≠ 0 from particular_normal_eq l _ hphase rfl n z ▸
      piece_normal_ne standardRegion _ _ n $ positiveDomain_chart hz) $ (em _).elim (fun hr ↦ common_amplitude_tangent _
            (carrierCells l) (data_cutoff_support x l j) _ fun k hk ↦
            (data_control_cover x H.inputSupport hN l j n k (strip_domain_eq ▸ ⟨hz.1, hr⟩) hk).symm.imp
              (fun ⟨ha, _⟩ ↦ ha.eq_of_nhds) fun hc ↦ (native_tangency_germ j l n k hc).eq_of_nhds)
        fun hr ↦ by simp [hzero n z hz.1 hr, normalDot]
end ActualCurrentParticularPhysical
-- === NavierStokes.ActualCyclePreservation ===
namespace ActualCyclePreservation
open CorrectionState ActualIterationLedger ActualPrimary CommonWindow CorrectionAnalyticStep HarmonicMeanInteraction HarmonicResidual LocalizedWaveBounds SignedMeanGain ActualCycleParameters ActualInitialization ActualParticularCycleData ActualSignedStageControls ActualWaveRegularityData Finset LabelSumBounds
open ActualInitialMeanEquation (common_graphOperators streamIncrement_meanDivergence)
abbrev Index := ActualInitialization.Index
theorem kappa_small : ChartScales.kappa ≤ 1/100000 := le_rfl
variable {B N0}
open ActualInitialMean ActualPrimaryCovariance HarmonicCalculus LinearWaveBounds in
theorem family_primary_regular
    (f : SignedFamily ActualInitialization.geometry.strip envelope α δ β η)
    a
    (hp : f.primary = tangentBlock)
    (hl : a.labels = activeLabels standardRegion B N0) :
    AngularSmooth ActualInitialization.geometry.domain (primaryField f a) ∧
      OscillationPeriodic ActualInitialization.geometry.carrier (primaryField f a) :=
  by simp_rw [primaryField, hp, hl, tangentBlock_represents]; exact ⟨tangent_angularSmooth B N0, fun n R s _ θ Y k ↦ funext fun i ↦ sum_congr rfl fun l hl ↦ by
    simpa [chartDeck, pointDeck, TorusAverages.latticePoint] using
      show chartTangentVelocity l.2 l.1 n ((((R, s), Y), θ) + chartDeck k) i = chartTangentVelocity l.2 l.1 n _ i by
        unfold chartTangentVelocity WaveCoefficients.withCutoff vectorMode mode carrier
        simp (disch := simp_all [active_cover_le, activeLabels_product]) [chart_cutoff_periodic, chart_amplitude_periodic, chart_phase_periodic]⟩
theorem core_restrict (hN : geometricThreshold ≤ N0) {f : ℕ → Index B N0 → MeanPoint → ℝ}
    (hf : LocalUnweighted ActualInitialization.geometry.strip meanControlCell α f) :
    LocalUnweighted ActualInitialization.geometry.strip (fun n l ↦ refinedCarrier l n) α f :=
  hf.restrict (fun ⟨n, l⟩ z ⟨hz, hc⟩ ↦ ⟨hz, by
    have h := (mem_refinedCarrier_iff l n $ strip_time z hz).mp hc
    obtain ⟨k, hk⟩ := labelCarrier_phaseCell hN l n (x := (z,0)) hz h.1
    use k, hk
    change SimilarityHomogeneity.chartQ _ (nativeSlow l.1 (toAbsolute n z)) ∈ Set.Icc (1 / 2 : ℝ) 2
    simpa only [nativeQ, nativeSlow_toAbsolute_eq_slowChange] using h.2.2⟩) rfl rfl
section
variable {σ} {x : ActualCycleState B N0}
open ActualSignedOutputBounds ActualSignedGaussian LocalSignedRequest ActualSignedCommonDynamics ActualWaveCoefficientPeriodicity SignedWaveUpdate
theorem signed_request_jets (first : MeanGain x σ) :
    RequestJets (σ-ChartScales.kappa) $ (fixedParameters B N0).signedRequest x := by
  simpa [show (1+σ-ChartScales.kappa)-1 = σ-ChartScales.kappa by ring] using!
    requestJets_from_residuals ActualInitialization.geometry rfl (commonContext B) _ _
      first.primitive postParticular_reconstructed first.theta first.axial
/-- Rates for the three mean fields contributed by a correction cycle. -/
abbrev MeanStepRates (x : ActualCycleState B N0) (σ : ℝ) :=
  let U0 := x.state
  let e := (x.step (fixedParameters B N0)).state
  MeanClass ActualInitialization.geometry.strip (1+σ-2*ChartScales.kappa) (e.mean.angular - U0.mean.angular) ∧
    MeanClass ActualInitialization.geometry.strip (1+σ-2*ChartScales.kappa) (e.pressure - U0.pressure) ∧
    MeanClass ActualInitialization.geometry.strip (1+σ-2*ChartScales.kappa)
      (ActualInitialMean.stageStream B $ (fixedParameters B N0).afterSigned x)
variable (H : Invariant σ x) (hN : geometricThreshold ≤ N0) (hsig : 1/5 ≤ σ)
include H hN hsig
set_option maxHeartbeats 2500000 in
open GaugeDebtIncrement MeanIncrementBounds MeanStateRegularity LocalRankDefect HarmonicWaveInteraction ParticularWaveAssembly VariableGaugeMean
  UniformHarmonicInteraction GaugeMassPreservation in
theorem step_of_waves (W : StageWaves x σ) :
    Invariant (σ+1/10) (x.step (fixedParameters B N0)) ∧ MeanStepRates x σ := by
  let first := W.particularGain
  have sj := signed_request_jets first
  obtain ⟨wt, wS, wu, _⟩ := block_bounds sj
  rw [sub_add_eq_add_sub, add_comm σ] at wt wu
  rw [sub_sub, ← two_mul] at wu
  have wp := amplitude_bounds H hN
  let a := assembly x H hsig wp wt wu hN refinedCarrier_subset_broad
    $ fun l ↦ inputSupport_mono (W.particularSupport l) $ refinedCarrier_subset_broad l
  have hprimary := family_primary_regular _ a rfl rfl
  have nm i := core_restrict hN (slowNormal_local B N0 i)
  have fr := (core_restrict hN $ frequency_local B N0).congr_values fun i _ ↦ congrFun (H.carrier i.2).frequency i.1
  have an := (core_restrict hN $ angularFrequency_local B N0).congr_values fun i _ ↦
    congrArg Int.cast $ congrFun (H.carrier i.2).angular i.1
  have Ph := H.phase
  have ws2 l n i : SmoothCoefficients ActualInitialization.geometry.domain $ ((fixedParameters B N0).signedBlock x l).velocity n i :=
    coefficients_full_smooth sj l n i
  have ps2 l n : SmoothCoefficients ActualInitialization.geometry.domain $ ((fixedParameters B N0).signedBlock x l).pressure n :=
    signed_pressure_coefficients_smooth l _ ((common_bounds sj).pressure.each l) n
  have gs2 l n i : SmoothCoefficients ActualInitialization.geometry.domain $ ((fixedParameters B N0).signedGaussianBlock x l).velocity n i :=
    signed_gaussian_coefficients_smooth l _ ((ActualSignedGaussian.globalGaussian_all_gains sj 0).each l) n i
  obtain ⟨wtf, wtp, wtr⟩ := finite_regular x.labels (fun l ↦ ((fixedParameters B N0).signedTangent x l).oscillation)
    fun l ↦ supported_block_regular l _ rfl
    (fun n i ↦ smooth_conjugatePair (smooth_zeroSection $ contDiffOn_pi.mp (signed_raw_full_regular l _
      ((common_bounds sj).amplitude.each l) n) i) 1)
    (fun n hn k i ↦ conjugatePair_translation ((fullSection_translation
      (signed_coefficient_translations l _ _ _ _ n hn k).1).component i) 1)
    (tangent_inputSupport l _ _).velocity
    (coefficientBlock_zero_coefficient ..).1
  obtain ⟨H1, p1, t1, z1, b1⟩ := W.particularGain
  open HarmonicStructurePreservation PeriodizedSignedParameters MeanStageRegularity CrossBasedMeanComposition CycleParameters ContinuousLinearMap Geometry MovingField in
  have ⟨R, Bands, RC, IS, Z, Zp0, Zg, CS, PS, GS, So, Wv, Pr, Df, Cu, Co, _, _, BaseC, MeanD, De, Pm, _, Ma, GF, AF⟩ := H
  have Op := operators B
  have : ChartScales.kappa = 1/100000 := rfl
  have Ba := base_bounds B
  have hr := (slowGeometry Op).radial_class.smooth
  have E3 := strip_subset ActualInitialization.geometry
  have E4 := inner_pos ActualInitialization.geometry
  have E5 := exponent_pos ActualInitialization.geometry
  have E6 := length_eq ActualInitialization.geometry
  have hsigned i j :=
    ((wt i j).add $ (wu i j).mono_exponent $ by linarith).congr fun _ _ _ _ ↦
      add_sub_cancel ..
  have he : covarianceIncrement (afterParticular (fixedParameters B N0) x).oscillation
      (signedVelocity (fixedParameters B N0) x) = incrementTensor _ a :=
    beforeSignedBlock_represents (fixedParameters B N0) x R ▸ signedVelocity_split .. ▸ rfl
  have H2 := W.signedPrimitive
  have hRG := H2.rankGeometry
  have hM1 : (afterParticular (fixedParameters B N0) x).mean = x.state.mean := updated_zeroTriple _
  obtain ⟨gain, m2, n2⟩ := signed_mean_gain_of_cross_defects
    ActualInitialization.geometry a H1 rfl (GaugeMomentBalances.reconstructState_idempotent ..)
    (by simpa only [State.meanAng, hM1] using (Ma · · · |>.1))
    (by simpa only [State.meanAx, hM1] using (Ma · · · |>.2))
    he hsig kappa_small Op W.signedMoving (fun i j ↦ add (of_regular
    (bilinearCovariance_comm .. ▸ bilinearCovariance_regular _ wtf hprimary.1 wtr j i) $ hprimary.2.bilinearCovariance wtp)
    $ of_regular (bilinearCovariance_regular _ wtf hprimary.1 wtr i j) $ wtp.bilinearCovariance hprimary.2) t1 z1 b1 _ fun n hn z hz ↦ ActualSignedMeanBinding.family_requested_cross_tail rfl rfl rfl hn hz
  have hP12 : MeanClass ActualInitialization.geometry.strip (1+σ-2*ChartScales.kappa) $ (afterSigned (fixedParameters B N0) x).pressure - x.state.pressure :=
    class_congr ((p1.mono_exponent $ by linarith).add gain.pressure) fun n x _ ↦ by simp; ring!
  have hC2 : CumulativeBounds ActualInitialization.geometry.strip $ afterSigned (fixedParameters B N0) x :=
    ⟨(show (afterSigned (fixedParameters B N0) x).mean = x.state.mean from (updated_zeroTriple _).trans hM1) ▸ Cu.velocity, by
      simpa using Cu.pressure.add (hP12.mono_exponent $ by linarith)⟩
  have Ht := H2.theta E4
  have Hz := H2.axial_reconstructed E4 E5 E6 rfl
  obtain ⟨hInc, pm, hc, hDebt, hTheta, hAxial, hStream⟩ := meanStages_constructed _ _ _ _ _ _ _ E4 E5
    _ _ _ _ _ E6
    (β := 1 + (σ + 1 / 10)) (τ := σ + 1 / 10)
    rfl (by linarith) (by linarith)
    (by linarith) (by linarith)
    outgoing.data.h_pos.le (fun _ ↦ le_max_right ..) _ (native_le_index_add h outgoing.data.h_pos.le) rfl (fun _ ↦ rfl) Op Ba hC2
    H2 (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl) gain.theta gain.axial
    (m2.mono_exponent $ by linarith) (n2.mono_exponent $ by linarith) gain.debt
    hRG rankAmplitude_pos.ne' active_left_before_rank rank_before_active_right
  have hNewSupport l := inputSupport_addBlock (inputSupport_addBlock (IS l) $ W.particularSupport l) $ W.signedSupport l
  have hNewReal l n i : ConjugateSymmetric $ ((x.step (fixedParameters B N0)).blocks l).velocity n i :=
    symmetric_add (symmetric_add (RC l n i) fun _ _ ↦ (assembledBlock_real ..).1 ..) $
      coefficientBlock_symmetric n i
  have pp := (pressure_coefficients_smooth H hN · · · |>.mono E3)
  have hm := meanIncrement_of_cumulative Cu.velocity
  have hS {f : Fin 3 → ℤ → Index B N0 → ℕ → MeanPoint → ℂ} {α} (h : ∀ i j, UniformWaveClass ActualInitialization.geometry.strip envelope α $ f i j) l n i j :=
    (h i j).smooth l n
  have hbefore i j := (Wv i j).add $ (wp i j).mono_exponent $ by linarith
  have hsdiv l := withCarrier_of_same (signed_carrier x l) ▸
    show ModeSolenoidal ActualInitialization.geometry.strip (commonContext B) $ (fixedParameters B N0).signedBlock x l from
      modeSolenoidal sj (fullRequest_angle_frozen _ _ _ _ _) l
  have hbdiv l := modeSolenoidal_addBlock_withCarrier (hS Wv l) (hS wp l) (Ph l) (So l) $ solenoidal H hN l
  have hm' := updated_zeroTriple x.state.mean ▸ hm
  have hWave i j := (hbefore i j).add $ (hsigned i j).mono_exponent $ by linarith
  have hRankPrimitive := rankStage_primitive H2.temporal hRG E6 axial
  have hNewGaussian l n i :
      (x.step (fixedParameters B N0)).gaussian l n i 0 = 0 := by
    simp [CycleState.step,
      Zg, particularGaussianBlock_zero (fixedParameters B N0) x l n i, signedGaussianBlock_zero (fixedParameters B N0) x l n i]
  have hAR i j : MeanClass ActualInitialization.geometry.strip 1 $ (afterRank (fixedParameters B N0) x).covariance i j := by
    erw [CycleParameters.afterRank, rankStage_covariance, CycleParameters.afterTemporal,
      temporalStage_covariance, waveStage_covariance, waveStage_covariance]
    exact ((Co i j).add (particular_covariance H hN hsig i j |>.mono_exponent $ by linarith)).add $ (he ▸ (signed_tensor_bounds hsig kappa_small _ a).1) i j |>.mono_exponent $ by linarith
  have Zp l := zeroMode_addBlock (Z l) $ particularBlock_zero (fixedParameters B N0) x l
  have hNewRep := next_representation (fixedParameters B N0) x R $ signed_carrier x
  refine ⟨⟨hNewRep,
    next_coefficient_bands (fixedParameters B N0) x Bands, hNewReal, hNewSupport,
    fun l ↦ zeroMode_addBlock (Zp l) $ ((fixedParameters B N0).signed l).exactBlock_zero _ _,
    fun l n ↦ show (finalBlock (fixedParameters B N0) x l).pressure n 0 = 0 by
      simp [finalBlock, CorrectionStep.addBlock, Zp0, particular_pressure_zero, CycleParameters.signedBlock,
        PeriodizedSignedParameters.exactBlock_pressure_zero], hNewGaussian,
    ?_, ?_, ?_,
    fun l ↦ modeSolenoidal_addBlock_withCarrier (hS hbefore l) (hS hsigned l) (Ph l) (hbdiv l) $ hsdiv l, hWave,
    fun j ↦ ((Pr j).add $ (particular_pressure_bounds H hN j).mono_exponent $ by linarith).add $ (wS j).mono_exponent $ by linarith,
    fun i j ↦ (((Df i j).add $ (wp i j).mono_exponent $ by linarith).add
      $ (hsigned i j).mono_exponent $ by linarith).congr fun l n z _ ↦ by
        simp [sub_add_eq_add_sub]
        rfl, { hc with },
    hAR,
    meanStage_residual_uniform (commonContext B) _ (by linarith) _ _ _
      (by erw [next_mean, afterSigned_mean]
          simp [updated, add_assoc]
          and_intros <;> rfl) Ba.smooth
      hC2.velocity.smooth
      hInc
      (finalBlock (fixedParameters B N0) x) (fun i j _ ↦ hWave i j) nm fr an
      (fun n l _ hz ↦ block_velocity_zero_germ_of_inputSupport ActualInitialization.geometry.domain_open (refinedCarrier_closed l) (hNewSupport l)
        (hNewReal l) n (E3 hz)) _ 0 0 (by simp [BandLimited])
      (fun i j hj ↦ ((((((particular_linear_bounds H hN i j hj).mono_exponent $ by linarith).add
        $ (interactionBlock_uniform (commonContext B) _ (by linarith) hm
        (fun i j _ ↦ Wv i j) (fun i j _ ↦ wp i j) Z (particularBlock_zero (fixedParameters B N0) x) Bands.velocityPressure
        (particularBlock_band (fixedParameters B N0) x) Ph So (solenoidal H hN) nm fr an
        (fun n l _ hz ↦ block_velocity_zero_germ_of_inputSupport ActualInitialization.geometry.domain_open (refinedCarrier_closed l)
          (W.particularSupport l) (fun _ _ _ _ ↦ (assembledBlock_real ..).1 ..) n (E3 hz))
        (fun l n z _ ↦ envelope_nonneg l n z) (fun l n z _ ↦ envelope_le_one l n z) hj i).mono_exponent $ by bound).congr fun l n z hz ↦
      (add_assoc ..).trans (eq_add_of_sub_eq' $ residualBlock_wave_update_split
        ActualInitialization.geometry.strip.isOpen_domain (commonContext B) _ _ (updated_zeroTriple _) _ _ _ _ 0 n
        (hr n) (Ph l n) (tripleField_smooth Ba.smooth n)
        (tripleField_smooth hm.smooth n) (hS Wv l n)
        (hS wp l n) (PS l n · |>.mono E3) (pp l n) hz j i).symm).add
        $ (linearGood_bounds sj
          (fullRequest_angle_frozen _ _ _ _ _) (fullRequest_torus_frozen _ _ _ _ _ _)
          ((fixedParameters B N0).beforeSignedBlock x) (fun l ↦ { signed_carrier x l with }) i j hj).mono_exponent $ by linarith).add
        $ (interactionBlock_uniform (commonContext B) _ (by linarith) hm' (fun i j _ ↦ hbefore i j) (fun i j _ ↦ hsigned i j)
        Zp
        (fun _ ↦ exactBlock_zero _ _ _) (fun l ↦ addBlock_band (Bands.velocityPressure l) $ particularBlock_band (fixedParameters B N0) x l)
        (fun _ ↦ coefficientBlock_band ..) Ph hbdiv hsdiv nm fr an
        (fun n l _ hz ↦ block_velocity_zero_germ_of_inputSupport ActualInitialization.geometry.domain_open (refinedCarrier_closed l)
          (W.signedSupport l) coefficientBlock_symmetric n (E3 hz))
        (fun l n z _ ↦ envelope_nonneg l n z) (fun l n z _ ↦ envelope_le_one l n z) hj i).mono_exponent $ by bound).congr fun l n z hz ↦
      (add_assoc ..).trans (eq_add_of_sub_eq' $ residualBlock_wave_update_split
        ActualInitialization.geometry.strip.isOpen_domain (commonContext B) (afterParticular (fixedParameters B N0) x) _ (updated_zeroTriple _) (beforeSignedBlock (fixedParameters B N0) x l) _
        _ _ _ n
        (hr n) (Ph l n) (tripleField_smooth Ba.smooth n)
        (tripleField_smooth hm'.smooth n) (hS hbefore l n)
        (hS hsigned l n) (SmoothCoefficients.add (PS l n · |>.mono E3) $ pp l n) (ps2 l n · |>.mono E3) hz j i).symm) $ by linarith,
    by
      have hMeanGood n y hy i :=
        meanGoodResidual_of_lift (commonContext B) _ n y i
        (next_base_error (fixedParameters B N0) x ▸ BaseC n y hy i)
        (hNewRep.gaussian_angularContinuous n y i) hNewRep.alias_eq_lift $ hNewRep.gaussianMean H.angular hNewGaussian
      refine ⟨class_congr (hTheta.sub $ (AF _).clm $ proj 1) ?_,
        class_congr (hAxial.sub $ (AF _).clm $ proj 2) ?_⟩
      all_goals
        intro n y hy
        simp [hMeanGood n y hy, next_aliasSlice, temporalAliasState, pressureAliasState]
        ring!,
    by simpa only [State.errBase, next_base_error] using BaseC,
    fun n y hy ↦ by
      have hyr := (ActualInitialization.geometry.strip_radius_pos hy).ne'
      have hT := (temporalIncrement_moving H2 E4 E5 E6 rfl h (index h) axial).regular
      erw [next_mean, meanDivergence_updated (commonContext B) ActualInitialization.geometry.domain_open (Pm.mean.regular.updated hT).smooth (rankIncrement_moving hRG E6 axial).regular.smooth n (E3 hy),
        meanDivergence_updated (commonContext B) ActualInitialization.geometry.domain_open Pm.mean.regular.smooth hT.smooth n (E3 hy),
        streamIncrement_meanDivergence (common_graphOperators B)
          (temporalPotential_moving H2 E4 E5 E6 rfl h (index h)) n (E3 hy) hyr,
        streamIncrement_meanDivergence (common_graphOperators B)
          (rankPotential_moving hRG E6) n (E3 hy) hyr, MeanD n y hy, add_zero, add_zero],
    hDebt, { hRankPrimitive with }, rfl,
    rankStage_zeroMassesOn E4 hRG H2.temporal.mean.regular axial $
      temporalStage_zeroMassesOn _ _ E4 E5 E6 _ _ _ _ _
        (H2.mean.2.1 · |>.continuousOn) (H2.mean.3.1 · |>.continuousOn) Ht.smooth Hz.smooth Ht.periodic Hz.periodic Hz.supported
        fun n y hy ↦ by simpa only [State.meanAng, State.meanAx, afterSigned_mean] using Ma n y hy,
    fun β i j ↦ ((GF ..).add $ particular_gaussian_bounds H hN ..).add $ gaussianBlock_jets sj ..,
    fun β ↦ by
      rw [next_aliasSlice]
      exact ((AF β).add $ ActualInitialExcluded.temporalAlias_flat B H2 rfl gain.axial β).add $
        (ActualInitialExcluded.pressureAlias_flat B hRankPrimitive Op Ba hc hAR β).sub
        (ActualInitialExcluded.pressureAlias_flat B Pm Op Ba Cu Co β)⟩,
    class_congr hInc.angular fun n y _ ↦ by
      erw [next_mean]
      simp [updated]
      abel,
    class_congr (hP12.add pm) fun n x _ ↦ by
      simp
      ring!,
    hStream⟩
  all_goals
    intros
    refine .add (.add ?_ ?_) ?_
  all_goals simp [CS, coefficients_smooth H hN, ws2, PS, pressure_coefficients_smooth H hN, ps2, GS, particular_gaussian_smooth H hN, gs2]
open PeriodizedSignedParameters
theorem stage_waves (T : ActualCyclePeriodicity.Periodic x) :
    StageWaves x σ := by
  obtain ⟨hs, hp⟩ := cycle_fields_regular H T
  obtain ⟨hps, hpp, hpu⟩ := finite_regular _ _ fun l ↦ supported_block_regular l (block x l)
    (H.carrier l).phase.symm (coefficients_smooth H hN l)
    (ActualCyclePeriodicity.particular_ordered H T l · · · |>.1) (block_inputSupport H hN l).velocity
    $ (parameters B N0).particularBlock_zero x l
  obtain ⟨hth, hz⟩ := H.raw_mean_bounds angularMode_ne_zero
  have first : MeanGain x σ := waveStage_mean_gain ActualInitialization.geometry (commonContext B) x.state _ _ _ H.primitives H.pressure_reconstructed (operators B) hth hz H.debt
    (covarianceIncrement_moving standardRegion hs hps hpu hp hpp) (particular_covariance H hN hsig)
  obtain ⟨hss, hsp, hsu⟩ := finite_regular _ _ fun l ↦
    supported_block_regular l _ (by rfl)
      (coefficients_full_smooth (signed_request_jets first) l)
      (signed_coefficients x l · · · |>.1)
      (refined_signed_inputSupport ..).velocity
      (exactBlock_zero _ _ _)
  exact ⟨first, block_inputSupport H hN, (refined_signed_inputSupport · ..),
    covarianceIncrement_moving _ (hs.add hps) hss hsu (hp.add hpp) hsp⟩
end
structure RunInvariant {B N0 : ℕ} (σ : ℝ) (x : ActualCycleState B N0) : Prop where
  analytic : Invariant σ x
  coherent : Coherent x
  periodic : ActualCyclePeriodicity.Periodic x
variable (B N0) (hN : geometricThreshold ≤ N0) (j)
include hN
open ActualInitialCoherence in
theorem state_runInvariant :
    RunInvariant (sigma j) $ state B N0 j :=
  j.rec ⟨by simpa using! initial_invariant_on B N0 initial_inputSupport,
    ⟨initialized_on_overlap B N0, fun l n m k hi ↦ ⟨fun x _ ↦ (chartCoefficients_phase _ _ _ _).trans $
      (by simpa only [absoluteChart_apply, toAbsolute_bandChart hi] using!
        (chartCoefficients_phase _ _ m (GaugeStateCoherence.bandChartEquiv h n m k x, 0)).symm),
    rfl, angularMode_ne_zero l n,
    fun x _ θ i ↦ (primaryBlock_represents l).1 ▸ congrFun (piece_velocity_band _ _ _ _ _ _ hi _) i,
    fun x _ θ ↦ (primaryBlock_represents l).2 ▸ piece_pressure_band _ _ _ _ _ hi _,
    fun x _ θ i ↦ show (gaussianBlock l).oscillation n _ i = _ * (gaussianBlock l).oscillation m _ i from gaussianBlock_represents l ▸ congrFun (piece_excluded_band _ _ _ _ _ hi _) i, by norm_num⟩⟩,
    ActualCyclePeriodicity.initial B N0⟩ fun j ⟨H, C, P⟩ ↦
    have W := stage_waves H hN (sigma_admissible j) P
    sigma_succ j ▸ ⟨(step_of_waves H hN (sigma_admissible j) W).1, step H W C, ActualCyclePeriodicity.step H P⟩
theorem state_invariant :
    Invariant (sigma j) $ state B N0 j :=
  (state_runInvariant B N0 hN j).analytic
theorem state_coherent :
    Coherent $ state B N0 j :=
  (state_runInvariant B N0 hN j).coherent
theorem state_waveData :
    StageWaves (state B N0 j) $ sigma j :=
  stage_waves (state_invariant B N0 hN j) hN
    (sigma_admissible j) (state_runInvariant B N0 hN j).periodic
theorem state_meanGain :
    MeanGain (state B N0 j) $ sigma j :=
  (state_waveData B N0 hN j).particularGain
theorem state_meanRates : MeanStepRates (state B N0 j) $ sigma j :=
  (step_of_waves (state_invariant B N0 hN j) hN
    (sigma_admissible j) $ state_waveData B N0 hN j).2
open ActualInitialCoherence (StateBand) in
theorem state_wave_overlaps j n m k (hi : index h n + k = index h m) :
    let x := state B N0 j
    let p := fixedParameters B N0
    StateBand n m k (p.afterParticular x) ∧
      StateBand n m k (p.afterSigned x) :=
  (waves (state_invariant B N0 hN j) (state_waveData B N0 hN j) (state_coherent B N0 hN j) n m k hi).imp_right And.left
end ActualCyclePreservation
namespace ActualMeanPhysicalData
open ActualCyclePreservation CorrectionInitialization.ActualPrimary ActualInitialCoherence GaugeMomentBalances PrimaryTargetBounds CoordinateAlgebra ChartScales Atlas Atlas.StateOverlap
variable (B) {N0} (hGeom : geometricThreshold ≤ N0)
include hGeom
theorem angularIncrement_overlap j :
    OverlapLaw standardRegion.carrier (A h)
      $ (state B N0 $ j + 1).state.mean.angular - (state B N0 j).state.mean.angular := by
  refine .sub ?_ ?_
  all_goals exact angular (state_coherent B N0 hGeom _).state

theorem pressureIncrement_overlap j :
    OverlapLaw standardRegion.carrier (2 * A h)
      $ (state B N0 $ j + 1).state.pressure - (state B N0 j).state.pressure := by
  refine .sub ?_ ?_
  all_goals exact pressure (state_coherent B N0 hGeom _).state

theorem stream_overlap j :
    OverlapLaw standardRegion.carrier (A h - 1 / 2) $ cycleStreamScalar B N0 j :=
  let H := (state_waveData B N0 hGeom j).signedPrimitive
  stageStream_overlap (state_wave_overlaps B N0 hGeom j · · · · |>.2) H rfl H.temporal

theorem angularIncrement_moving j : MovingField standardRegion commonGauge.inner commonGauge.outer
    $ (state B N0 $ j + 1).state.mean.angular - (state B N0 j).state.mean.angular := by
  refine .sub ?_ ?_
  all_goals exact (state_invariant B N0 hGeom _).primitives.mean.angular

theorem pressureIncrement_moving j : MovingField standardRegion commonGauge.inner commonGauge.outer
    $ (state B N0 $ j + 1).state.pressure - (state B N0 j).state.pressure := by
  refine .sub ?_ ?_
  all_goals exact (state_invariant B N0 hGeom _).primitives.pressure (leftRadius_pos nominal)
                (radialExponent_pos outgoing.h_nonneg) commonGauge_length (state_invariant B N0 hGeom _).pressure_reconstructed
open MeanStageRegularity in
theorem stream_moving j : MovingField standardRegion commonGauge.inner commonGauge.outer
    $ cycleStreamScalar B N0 j :=
  let H := (state_waveData B N0 hGeom j).signedPrimitive
  have hd := radialExponent_pos outgoing.h_nonneg
  (temporalPotential_moving H (leftRadius_pos nominal) hd commonGauge_length rfl h _).add $
    rankPotential_moving (rank_geometry_of_primitive H.temporal) commonGauge_length
end ActualMeanPhysicalData

end NavierStokes
end
