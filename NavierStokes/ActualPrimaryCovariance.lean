import NavierStokes.ClosedNativeWaveIdentities

/-!
# Actual primary covariance

Rank patches of the slow base, the actual primary windows, phases and covariance, copy charts,
phase defects, copy envelopes, and the weighted phase jets of the actual primary copies.
-/

attribute [local simp] Prod.slowPair Prod.torusCoord

open scoped BigOperators ContDiff Topology InnerProductSpace
noncomputable section
namespace NavierStokes
open MeanChartCompatibility (absoluteSlow meanChart_apply)
open PhysicalParticularWave (parameterChange)
open PrimaryCopyBounds NominalConeAssembly PeriodizedWaveBounds ParticularWaveAssembly PeriodicPhaseAssembly VariableGaugeMean Filter Function Set WeightedClasses CommonCoverSolve CoordinateAlgebra CopyAngularInvariance CorrectionState HarmonicCalculus LabelSumBounds LocalSignedRequest PartitionedCovariance PrimaryFieldAssembly PrimaryResidualClass PrimaryTargetBounds Real ReservedPatches SimilarityCoordinates SquaredPartition StateMomentBalances TorusAverages WaveEdgeExtension
-- === NavierStokes.BaseRankPatch ===
namespace BaseRankPatch
open AssembledSlowBase BaseChartJets GlobalSlowProfiles MeanRankUpdate ModulatedProfileAssembly OutgoingProfile EntranceAlignedBase FinalSlowBase SolenoidalDiagonal
open SlowBorelBase hiding Inner
section
variable (h : ℝ) (s : R2)
def rankScale :=
  coordinateQ (2 * h) s
def rankEta :=
  coordinateEta (2 * h) s
def rankLength :=
  sqrt $ rankScale h s
def rankVelocity :=
  rankScale h s ^ (-A h)
end
def rankCoefficient F XR s :=
  shapedAmplitude (radialAmplitude F XR 0) $ rankEta F.h s
section
variable {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {s : R2} (hs : 0 < s.1)
include hh hh1 hs
theorem rankScale_pos : 0 < rankScale h s :=
  (coordinateQ_spec (by linarith) (by linarith) hs).1
theorem rankLength_pos : 0 < rankLength h s :=
  sqrt_pos.mpr $ rankScale_pos hh hh1 hs
end
variable {F : Profile} {W : NominalProfile.Witness F} (H : Certificate W) {ld : LoopData W} (v : Witness ld) (upper : ℝ) (B : ℕ) (Q : ℝ) (s : R2) (R : ℝ)
def angularSlice :=
  R * frequency (scales H v upper B) F.h W.norm
    (coefficients H v) Q (R, s)
def axialSlice :=
  axial (scales H v upper B) F.h
    (coefficients H v) Q (R, s)
theorem rank_fields
    {s} (hs : 0 < s.1) {R}
    (hR : R ∈ Ioo
      (rankLength F.h s * radialSupportLeft F W.radius .mean)
      (rankLength F.h s * radialSupportRight F W.radius .mean)) :
    angularSlice H v upper B Q s R =
      background F.lam (rankCoefficient F W.radius s)
        (rankLength F.h s) (rankVelocity F.h s) R ∧
      axialSlice H v upper B Q s R = 0 := by
  have hell := rankLength_pos F.h_pos F.h_lt_half hs
  have hRp :=
    (mul_pos hell $ radialSupportLeft_pos F _
      W.radius_pos .mean).trans hR.1
  let e0 := show (R / rankLength _ s) ^ 2 / 2 =
      (normalizedCoordinates _ (R, s)).2.1 by
      rw [div_pow, rankLength, sq_sqrt (rankScale_pos F.h_pos F.h_lt_half hs).le, normalizedCoordinates_eq]
      exact div_right_comm _ _ _
  have hc : (normalizedCoordinates F.h (R, s)).1 = rankScale F.h s ∧ (normalizedCoordinates F.h (R, s)).2.2 = rankEta F.h s := by
    rw [normalizedCoordinates_eq]
    exact ⟨rfl, rfl⟩
  have hv a q (p : Inner)
      (hp : p.1 ∈ window F W.radius .mean) (heta : |p.2| ≤ 1) :
      normalizedSwirl a F.h W.norm
          (coefficients H v) (q, p) =
        xAmplitude F W.radius p.2 * p.1 ^ (-(1 / 2 + F.lam)) ∧
        slowSum a F.h (coefficients H v).axial (q, p) = 0 := by
    let e1 := mem_window_pos F _ W.radius_pos .mean hp
    have hpos : right F W.radius .positive ≤ p.1 :=
      ((radius_strictMono W.radius_pos (a := rightClock F .positive) $ by grind [rightClock, leftClock, rightOffset, leftOffset]).trans hp.1).le
    have hzero := modulated_zero_fields H v e1.le heta
    have hz n (hn : 0 < n) : (coefficients H v).phi n p = 0 ∧ (coefficients H v).axial n p = 0 := by
      refine ⟨(extendedCoefficient_eq _ _ n 0 e1.le heta).trans $ (profiles_outer_phi _ hn (sqrt_le_sqrt $ by linarith)).trans ?_,
        (extendedCoefficient_eq _ _ n 1 e1.le heta).trans $ (profiles_outer_axial _ hn (sqrt_le_sqrt $ by linarith)).trans ?_⟩
      all_goals
        dsimp [modulatedScheme, scheme]
        apply cutoffLift_zero
        exact (cutoffStop_lt_patch H ld.after_initial).le.trans $ by
          dsimp [radialLeft]
          gcongr
          linarith [left_lt_right F _ W.radius_pos .positive]
    have := v.fields_outside _ fun hh ↦ lt_asymm (((repairPatch_before_positive W).trans
        $ left_lt_right F _ W.radius_pos .positive).trans_le hpos) hh.2
    have := W.heat_agreement (W.controls.heatJoin_lt_radius.trans $ matching_before_window W .mean hp)
      $ abs_le.mp heta
    have := heated_fields F _ W.radius_pos
      W.heatCoeff p.2 hp
    have := W.E_eq_sqrt_f e1
    have hs f (hf : ∀ n, 0 < n → f n p = (0 : ℝ)) : slowSum a F.h f (q, p) = f 0 p := by
      simp +contextual [slowSum, positiveSum, potentialSum, cutStage, positiveCoefficient, powerCoefficient, ite_apply, pos_iff_ne_zero, hf]
    constructor
    · unfold normalizedSwirl
      erw [hs _ fun n hn ↦ (hz n hn).1, hzero.1, ← show sqrt (2 * p.1) * v.profiles.f p =
        xAmplitude F W.radius p.2 * p.1 ^ (-(1 / 2 + F.lam)) by aesop]
      field_simp [W.axis.normalization_pos.ne']
    · exact (hs _
        fun n hn ↦ (hz n hn).2).trans
        $ hzero.2.1.trans $ by aesop
  have hv := hv (scales H v upper B)
    (Q * rankScale F.h s) _ (e0 ▸ radial_mem_window F _ W.radius_pos .mean $
      radial_closedPatch_subset F _ W.radius_pos .mean ⟨(le_div_iff₀' hell).mpr hR.1.le,
        (div_le_iff₀ hell).mpr $ by grind⟩) (normalizedCoordinates_eta F.h_pos F.h_lt_half hs).le
  constructor
  · unfold angularSlice frequency frequencyFactor axialFactor
    simp [hc.1]
    rw [hv.1, hc.2, ← e0, square_half_power $ div_pos hRp hell, rankCoefficient, shapedAmplitude, ← radialAmplitude_shape]
    unfold background scaleField FiveRowRank.background radialAmplitude rankVelocity
    simp
    field_simp
  · unfold axialSlice axial
    simp_all
end BaseRankPatch
-- === NavierStokes.CorrectionInitialization ===
namespace CorrectionInitialization
open ChartScales renaming Q → ChartScalesQ, S → ChartScalesS, epsilon → ChartScalesEpsilon open CurlClassBounds renaming complexify → CurlClassBoundsComplexify open LocalSignedRequest renaming SlowRegion → LocalSignedRequestSlowRegion open PressureStream renaming Lift → PressureStreamLift open TorusInverse renaming vector → TorusInverseVector open VariableGaugeMean renaming qLength → VariableGaugeMeanQLength
open ActualSignedGeometry PrimaryGeometryAssembly BaseChartJets PhaseCalculus NativeBandExtension SlotColoring Finset PrimaryPulseBounds ParticularWaveBounds HarmonicResidual OutgoingDilation OutgoingSchedule CommonCoverTransport Scaling BaseContextAssembly RankStateBounds PositiveRepresentatives
open ChartScales (Q_pos S_pos epsilon_pos slotLength timeCoefficient timeCoefficient_pos)
namespace GaugeInitialization
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
def retainPressureAlias (g : GaugeData S) (c : Context $ PressureStreamLift S)
    (u : State $ PressureStreamLift S) : State $ PressureStreamLift S :=
  { u with errors := ⟨u.errBase, u.errGauss,
      u.errAlias + pressureAliasState g c u⟩ }
end GaugeInitialization
section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem zeroMean_gr c (u : State D) (hm : u.mean = ⟨0, 0, 0⟩) :
    let o := c.operators
    let W := u.covariance
    u.gr c = -(o.radialDiv 1 (W 0 0) + o.dz (W 2 0) - o.invRadius * W 1 1) ∧
    u.thetaResidual c = o.radialDiv 2 (W 0 1) + o.dz (W 2 1) - o.radialDiv 2 c.virtualTheta ∧
    u.axialResidual c = o.radialDiv 1 (W 0 2) + o.dz (W 2 2 + u.pressure) - o.radialDiv 1 c.virtualAxial :=
  open MeanIncrementBounds Operators in by
  unfold State.gr gr State.thetaResidual thetaResidual State.axialResidual axialResidual flux radialRadial radialAngular thetaRadial thetaAxial axialRadial axialAxial time slowTime fastTime viscosity dr graphDerivative dz
  simp [funext_iff, hm]
end
namespace CommonWindow variable (D M : ℝ)
theorem distance (hm : m ∈ levels n) : n ≤ m + 4 ∧ m ≤ n + 4 := by grind [levels]
section
variable (h : ℝ)
def gap := nativeGap h + ChartScales.nativeIndex h 0
variable (hh : 0 ≤ h) (n)
include hh
theorem native_le_index_add :
    ChartScales.nativeIndex h n ≤ index h n + gap h := by
  rcases n with _ | n
  · unfold gap
    omega
  · obtain ⟨m, hm, he⟩ := mem_image.mp $ show index h _ ∈ _ from min'_mem _ _
    have := (distance hm).elim $ nativeIndex_gap h hh n.succ_pos $ by simp [levels] at hm
                                                                      omega
    simp [gap, ChartScales.nativeIndex] at *
    omega
end
section
variable (m : ℕ)
def gridRadius j :=
  ⌈M / width D j m + 2⌉
def grids : Finset Grid :=
  Fintype.piFinset fun j ↦ Icc (-gridRadius D M m j) $ gridRadius D M m j
end
def labels (n : ℕ) : Finset $ ℕ × Grid :=
  (levels n).biUnion fun m ↦ (grids D M m).image fun k ↦ (m, k)
theorem grid_mem_of_box {D M} (hm : 1 ≤ m)
    (hM : ∀ j, |slowCoord x j| ≤ M)
    (hx : x ∈ physicalBox D (m, k, false)) : k ∈ grids D M m := by
  refine Fintype.mem_piFinset.mpr fun j ↦ mem_Icc.mpr $ abs_le.mp ?_
  have hw := width_pos D j hm
  have := (abs_sub _ $ slowCoord x j - _).trans $ add_le_add (hM j) $ hx j
  simp [abs_of_pos hw] at this
  exact_mod_cast (show |(k j : ℝ)| ≤ M / _ + 2 by field_simp; linarith).trans $ Int.le_ceil _
theorem indexBounds h (hh : 0 ≤ h) :
    CommonBaseContext.IndexBounds h (index h) $ gap h :=
  ⟨by simpa [add_comm] using native_le_index_add h hh⟩
end CommonWindow
namespace ActualPrimary variable (n : ℕ)
open CommonWindow
abbrev profile := FinalSlowBase.actualProfile
abbrev outgoing := profile.outgoing
abbrev nominal := profile.nominal
abbrev h := outgoing.h
abbrev certificate := profile.certificate
abbrev modulation := profile.modulation
theorem hpos : 0 < h := outgoing.h_pos
theorem hhalf : h < 1 / 2 := outgoing.h_lt_half
def radialVector := TorusInverseVector .radial
def temporalVector := TorusInverseVector .temporal
theorem vectors_det : radialVector.1 * temporalVector.2 - radialVector.2 * temporalVector.1 ≠ 0 := by
  unfold radialVector temporalVector TorusInverseVector
  nlinarith [sq_nonneg $ sqrt 2 - 1]
def slots : SlotSystem (D h) h radialVector temporalVector := Classical.choice $ by
  obtain ⟨r, hr, hsep, hinj⟩ := SlotGeometry.exists_oriented_slots
    (Fintype.card Palette) (nativeGap h) radialVector temporalVector
  refine ⟨⟨r, hr, ?_, ?_⟩⟩
  · intro L x hx y hy hxy
    exact hinj (color L) x hx y hy
      $ torusEq_iff_quotientPoint_eq.mpr hxy
  · intro L M hLM
    have hc := open Fintype in show color L ≠ color M by
      intro hc
      exact colorData_proper (D h) hLM $ (equivFin Palette).injective hc
    have hd := nativeIndex_gap h hpos.le hLM.left_positive hLM.right_positive
      hLM.left_level_le hLM.right_level_le
    let e1 := nativeIndex h M.1 - nativeIndex h L.1
    let e2 := nativeIndex h L.1 - nativeIndex h M.1
    rcases le_total (nativeIndex h L.1) (nativeIndex h M.1) with hle | hle
    · simpa [show nativeIndex h L.1 + e1 = nativeIndex h M.1 by omega, slotSet, slotCenter] using (hsep (nativeIndex h L.1)
        e1
        (by omega) (color L) (color M) $ .inr hc)
    · have he := hsep (nativeIndex h M.1)
        e2
        (by omega) (color M) (color L) $ .inr hc.symm
      simpa [show nativeIndex h M.1 + e2 = nativeIndex h L.1 by omega, slotSet, slotCenter] using he.symm
def upper := 2 * activeRight nominal
structure Choice (B N0 : ℕ) where
  prepared : Prepared certificate modulation upper B slots.radius N0
  detGap : ℝ
  inverseLower : ℝ
  detGap_pos : 0 < detGap
  inverseLower_pos : 0 < inverseLower
  covariance : ∀ (L : Index nominal prepared.N) (p : SlowPoint),
    p ∈ positivePart (referenceSet nominal) →
    p ∈ (domain nominal prepared.N).carrier L →
    PrimaryCovarianceBounds.ZeroOrderBounds (sqrt $ ChartScalesS $ cellBand L)
      detGap inverseLower (movingWeight nominal p)
      (preparedCovariance prepared radialVector temporalVector L p)
      (actualTarget modulation p ·)
section
variable (B N0)
def choice : Choice B N0 := Classical.choice
  (have ⟨a, dg, il, hdg, hil, hb⟩ := exists_constructed_bounds
    certificate profile.fullTrueCone upper B slots.radius slots.radius_pos
    (le_max_left _ _) N0 radialVector temporalVector vectors_det
  ⟨⟨a, dg, il, hdg, hil, hb⟩⟩)
/-- The prepared chart shared by the phase and covariance readouts. -/
abbrev preparedFor := (choice B N0).prepared
abbrev preparedDomain := domain nominal (preparedFor B N0).N
abbrev Label := Index nominal (preparedFor B N0).N
def phases : Fin 2 →
    PhaseConstruction (preparedDomain B N0) :=
  construction (preparedFor B N0) slots.radius_pos
def covariance : Label B N0 → SlowPoint → Mat2 :=
  preparedCovariance (preparedFor B N0) radialVector temporalVector
end
abbrev signedPhase {B N0} (l : Label B N0 × Fin 2) := phases B N0 l.2
section
variable (B N0)
theorem phase_frequency j L :
    (phases B N0 j).phase.F L = frequencySlow certificate modulation upper B
      (cellBand L) := rfl
theorem threshold : N0 ≤ (preparedFor B N0).N := (preparedFor B N0).threshold
theorem covariance_bounds L p
    (hp : p ∈ positivePart (referenceSet nominal))
    (hL : p ∈ (preparedDomain B N0).carrier L) :
    PrimaryCovarianceBounds.ZeroOrderBounds (sqrt $ ChartScalesS $ cellBand L)
      (choice B N0).detGap (choice B N0).inverseLower
      (movingWeight nominal p) (covariance B N0 L p)
      (actualTarget modulation p ·) :=
  (choice B N0).covariance L p hp hL
theorem closedCone :
    ClosedCone (preparedFor B N0) radialVector temporalVector :=
  fun L p hp hL ↦ (covariance_bounds B N0 L p hp hL).strictCone
    (sqrt_pos.mpr $ S_pos L.val.property.1) (choice B N0).inverseLower_pos
end
section
variable {B N0 : ℕ} (j : Fin 2) (L : Label B N0) (p : SlowPoint) (x : MeanPoint)
abbrev position : SlowPoint :=
  absoluteSlow h (ChartScalesQ $ cellBand L) p
def similarityScale :=
  ChartScalesQ (cellBand L) *
    coordinateQ (2 * h) p.2
def spatialMask :=
  mask (D h) (label L)
    (similarityScale L p) $ position L p
abbrev pulseCoordinates : LinR MeanPoint (SlowPoint × ℝ) :=
  clockDiv ((phases B N0 0).L L)
def rawVelocity
    : Space :=
  amplitude (ChartScalesEpsilon h $ cellBand L)
    (spatialMask L x.1 * cutoff slots.radius x.2.1)
    (covariance B N0 L x.1) (actualTarget modulation x.1 ·) j •
    normalizedPulse ((phases B N0 j).frame L) ((phases B N0 j).lam L)
      ((phases B N0 j).u L) ((phases B N0 j).L L) (pulseCoordinates L x)
def gaussian :=
  GaussianTailFlat.profile (pulseCoordinates L x).2
def cutVelocity
    : Space :=
  gaussian L x • rawVelocity j L x
def rawPressure :
    MeanPoint → ℂ :=
  projectedPressure (ChartScales.carrier h $ cellBand L)
    ((phases B N0 j).phase.normal L $ clockReadout ·)
    ((phases B N0 j).phase.velocity L $ clockReadout ·)
    (rawVelocity j L)
    (fun x ↦ FrameCopy.baseOperator ((phases B N0 j).phase.F L x.1)
      ((phases B N0 j).phase.shear L $ clockReadout x) $ rawVelocity j L x)
    (fun _ ↦ 0)
def geometry : Geometry where
  gap := ChartScales.nativeIndex h $ cellBand L
  basis := (transverseChart
    (timeCoefficient_pos h $ cellBand L).ne').trans
      $ slotChart vectors_det
  center := slotCenter h
    (signedLabel (label L) j) -
      slots.radius • temporalVector
def clockWindow : ClockWindow where
  lower := (-slots.radius, 0)
  upper := (slots.radius, (phases B N0 0).L L)
  padding := min slots.radius ((phases B N0 0).L L) / 16
  padding_pos := div_pos (lt_min slots.radius_pos $ (phases B N0 0).L_pos L) (by norm_num)
def periodicPhase
    (Y : Plane) : ℝ :=
  (phases B N0 j).phase.pz L / (phases B N0 j).phase.epsilon L * p.2.2 +
    (phases B N0 j).phase.x0 L * p.1 -
      periodicClock (geometry j L) (clockWindow L).cutoff Y *
        ((phases B N0 j).phase.p L * (phases B N0 j).phase.F L p +
          (phases B N0 j).phase.pz L * (phases B N0 j).phase.G L p)
theorem length_sign :
    (phases B N0 j).L L = (phases B N0 0).L L := rfl
section
variable {L p} (hp : p ∈ (preparedDomain B N0).carrier L)
def sourcePair :
    SourcePair SlowPoint slots (label L) where
  domain := (preparedDomain B N0).carrier L
  point := p
  point_mem := hp
  frame j := (phases B N0 j).frame L
  lam j := (phases B N0 j).lam L
  rate j := (phases B N0 j).u L
  length j := (phases B N0 j).L L
  length_pos j := (phases B N0 j).L_pos L
  coefficient_continuous j := by
    let a := preparedFor B N0
    exact coefficient_continuous
      (family a j) outgoing.h_nonneg slots.radius_pos
      a.one_le_M a.u_pos a.u_le a.length_bound a.slot_bound
      (fun L ↦ a.large (cellBand L) L.property) L
  kinematics j := by
    let a := preparedFor B N0
    exact (family a j).kinematics
      outgoing.h_nonneg slots.radius_pos a.one_le_M
      (by simpa only [abs_of_pos a.u_pos] using a.u_le) a.length_bound a.slot_bound L
      (a.large (cellBand L) L.property) hp
  stretch _ := timeCoefficient h $ cellBand L
  stretch_pos _ := timeCoefficient_pos h $ cellBand L
  fits _ := le_rfl
  mode j := angularMode (preparedFor B N0) j L
  mode_ne j := angularMode_ne_zero (preparedFor B N0) j L
  phase j Y := ChartScales.carrier h (cellBand L) * periodicPhase j L p Y
theorem sourcePair_matrix :
    (sourcePair hp).sourceMatrix = covariance B N0 L p :=
  rfl
end
def commonAmplitude 
    (p : SlowPoint) (Y : Plane) : ComplexVector :=
  ∑' k : Frequency, CurlClassBoundsComplexify (cutVelocity j L (p, (geometry j L).coordinates k Y))
theorem commonAmplitude_eq_source {p}
    (hp : p ∈ (preparedDomain B N0).carrier L)
    Y :
    commonAmplitude j L p Y =
      (sourcePair hp).actualAmplitude vectors_det 1 (ChartScalesEpsilon h $ cellBand L)
        (actualTarget modulation p ·) (similarityScale L p) (position L p) j Y :=
  open SourcePair ContinuousLinearEquiv in by
  unfold commonAmplitude actualAmplitude
  rw [← (Equiv.neg Frequency).tsum_eq]
  congr 1
  ext k
  simp [nativeSource, nativeField, transverseStretch, cutVelocity, gaussian, rawVelocity, clockDiv_apply, localPrimaryProfile, cutoffPulse, amplitude, Geometry.coordinates, geometry, transverseChart_symm_apply, coverPower_apply, show latticePoint (-k) = -latticePoint k by simp [latticePoint], show (slotChart vectors_det).symm temporalVector = (0, 1) by simp [symm_apply_eq, slotChart_apply], nativeCoefficient]
  ring_nf!
end
def commonContext (B : ℕ) :=
  CommonBaseContext.context certificate modulation upper B $ index h
abbrev commonDirections B := directions (commonContext B)
def commonGauge : GaugeData Plane where
  radial := CommonBaseContext.reconstruction h (index h) $ radii_ordered nominal
  length _ := VariableGaugeMeanQLength $ 2 * h
@[simp] theorem commonGauge_length :
    commonGauge.length n = VariableGaugeMeanQLength (2 * h) := rfl
section
variable (L : Label B N0)
section
variable (p)
theorem spatialMask_eq :
    spatialMask L p =
      dyadicProfile (coordinateQ (2 * h) p.2) *
        nativeMask (cellBand L)
          (label L).2 p := by
  simp [spatialMask, PrimaryRepresentatives.physicalMask_nativeMask, dyadicMask, similarityScale, integerQ_nat,
    position, cellBand, label, ne_of_gt, unscaleSlow_scaleSlow, Q_pos]
variable (hm : spatialMask L p ≠ 0)
include hm
theorem spatialMask_native_support 
    :
    p ∈ tsupport (nativeMask (cellBand L)
      (label L).2) :=
  subset_closure $ right_ne_zero_of_mul $ spatialMask_eq L p ▸ hm
theorem spatialMask_q_range 
    :
    coordinateQ (2 * h) p.2 ∈ Ioo (1 / 2 : ℝ) 2 :=
  dyadicProfile_support ▸ left_ne_zero_of_mul (spatialMask_eq L p ▸ hm)
end
theorem spatialMask_carrier
    (hT : 0 < p.2.1) (hm : spatialMask L p ≠ 0) :
    p ∈ (preparedDomain B N0).carrier L :=
  native_support_in_carrier L
    ⟨spatialMask_native_support L p hm, hT⟩
def rankInner :=
  radialSupportLeft outgoing nominal.radius .mean
def rankOuter :=
  radialSupportRight outgoing nominal.radius .mean
def rankAmplitude :=
  radialAmplitude outgoing nominal.radius 0
def rankData : RankData Plane :=
  normalizedData (2 * h) (A h) rankAmplitude
    outgoing.lam rankInner rankOuter
theorem rank_radii_ordered : rankInner < rankOuter :=
  (radial_support_margins _ _ nominal.radius_pos .mean).2.1
theorem rankAmplitude_pos : 0 < rankAmplitude :=
  radialAmplitude_pos ..
theorem active_left_before_rank : leftRadius nominal < rankInner :=
  (sqrt_lt_sqrt (by linarith [activeLeft_pos nominal]) $ by
    unfold left radius
    linarith [activeLeft_lt_Xi nominal, nominal.controls.Xi_lt_heatJoin nominal.separated, nominal.controls.heatJoin_lt_radius,
      lt_mul_of_one_lt_right nominal.radius_pos $ one_lt_exp_iff.mpr
      $ outgoing.core.holdStart_pos.trans (clock_inside_wait outgoing .mean).1]).trans
    (radial_support_margins _ _ nominal.radius_pos .mean).1
theorem rank_before_active_right : rankOuter < rightRadius nominal := open OutgoingTail in
  (radial_support_margins _ _ nominal.radius_pos .mean).2.2.trans
    $ sqrt_lt_sqrt (mul_nonneg zero_le_two (right_pos _ _
    nominal.radius_pos .mean).le) $ mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left (exp_lt_exp.mpr $ by
      have := flattenEnd_gt_core outgoing.data
      dsimp [tailEnd, TailData.endpoint, Parameters.endpoint] at *
      linarith [(clock_inside_wait outgoing .mean).2, releaseStart_gt_flattenEnd outgoing.data,
        tailStart_gt_release outgoing.data, outgoing.pulseLength_pos])
    nominal.radius_pos) two_pos
variable (j : Fin 2) (L : Label B N0) (p : SlowPoint)
def tangentMode
    (Y : Plane) (theta : ℝ) : R3 :=
  fun i ↦ (vectorMode 1
    (fun z ↦
      (angularMode (preparedFor B N0) j L : ℝ) * z.2 +
        ChartScales.carrier h (cellBand L) * periodicPhase j L p z.1)
    (commonAmplitude j L p ·.1) (Y, theta) i).re
variable (hp : p ∈ (preparedDomain B N0).carrier L)
theorem tangentMode_eq_source
    Y theta :
    tangentMode j L p Y theta =
      (sourcePair hp).actualVelocity vectors_det 1 (ChartScalesEpsilon h $ cellBand L)
        (actualTarget modulation p ·) (similarityScale L p) (position L p) j Y theta := by
  ext
  simp [tangentMode, commonAmplitude_eq_source j L hp]
  rfl
theorem sourcePair_strictCone
    (hp : p ∈ (preparedDomain B N0).carrier L)
    (hK : p ∈ positivePart (referenceSet nominal))
    (hw : 0 < movingWeight nominal p) :
    SmoothCovariance.StrictCone (sourcePair hp).pairData.matrix
      (actualTarget modulation p ·) :=
  (sourcePair hp).sourceMatrix_eq ▸ closedCone B N0 L p hK hp hw
def physicalTangentMode
    (Y : Plane) (theta : ℝ) : R3 :=
  ChartScalesQ (cellBand L) ^ (-A h) • tangentMode j L p Y theta
abbrev toAbsolute : EquivR MeanPoint MeanPoint :=
  MeanChartCompatibility.meanChart h (Q_pos n) (CommonWindow.index h n)

def absoluteChart : EquivR WavePoint WavePoint :=
  (toAbsolute n).prodCongr (.refl ℝ ℝ)

@[simp] theorem absoluteChart_apply (y : WavePoint) :
    absoluteChart n y = (toAbsolute n y.1, y.2) := rfl

variable {B N0 : ℕ} (L : Label B N0)
def chartGeometry : Geometry :=
  { geometry j L with gap := ChartScales.nativeIndex h (cellBand L) - index h n }
theorem chartGeometry_coordinates
    (hi : index h n ≤ ChartScales.nativeIndex h (cellBand L))
    k Y :
    (geometry j L).coordinates k ((coverPower $ index h n).symm Y) =
      (chartGeometry n j L).coordinates k Y := by
  simp [Geometry.coordinates, chartGeometry, geometry]
  rw [← Nat.sub_add_cancel hi, coverPower_add, ContinuousLinearEquiv.apply_symm_apply,
    Nat.add_sub_cancel]
variable (j : Fin 2) (L : Label B N0)
def outerRawVelocity 
    (x : MeanPoint) :=
  outerCutoff (pulseCoordinates L x).2 • rawVelocity j L x
def attachedRawVelocity :
    MeanPoint → Space :=
  nativeExtension nominal (outerRawVelocity j L)
abbrev nativeCopyArgument (k : Frequency) (x : MeanPoint) : MeanPoint :=
  (x.1, (geometry j L).coordinates k x.2)
def uncutAmplitude 
    (p : SlowPoint) (Y : Plane) : ComplexVector :=
  ∑' k : Frequency,
    CurlClassBoundsComplexify (attachedRawVelocity j L (nativeCopyArgument j L k (p, Y)))
def periodicGaussian Y :=
  GaussianTailFlat.profile
    $ periodicClock (geometry j L) (clockWindow L).cutoff Y / (phases B N0 0).L L
theorem periodicGaussian_smooth :
    Sm $ periodicGaussian j L :=
  GaussianTailFlat.profile_contDiff.comp
    $ (periodicClock_contDiff _ $ clockWindow L).div_const _
theorem clockWindow_injective :
    InjOn quotientPoint
      $ ((geometry j L).center + (geometry j L).basis ·) '' (clockWindow L).outer :=
  (slots.injective _).mono $ clock_outer_in_slot slots vectors_det
    (l := signedLabel _ j) hpos.le
    ((choice ..).prepared.large _ L.property).four_le _
theorem rawVelocity_transverse x
    (hx : rawVelocity j L x ≠ 0) : x.2.1 ∈ Ioo (-slots.radius) slots.radius :=
  cutoff_support slots.radius_pos ▸ by simp_all [rawVelocity, amplitude]
theorem outerRawVelocity_core x
    (hx : outerRawVelocity j L x ≠ 0) : x.2 ∈ (clockWindow L).core := by
  have ⟨ho, hu⟩ := smul_ne_zero_iff.mp hx
  have hL := (phases B N0 0).L_pos L
  have ⟨h1, h2⟩ := outerCutoff_support $ subset_tsupport _ ho
  simp [clockDiv_apply, le_div_iff₀ hL, div_le_iff₀ hL] at h1 h2
  exact ⟨Ioo_subset_Icc_self $ rawVelocity_transverse j L x hu, by simp [clockWindow]; constructor <;> linarith⟩
theorem cutVelocity_eq_outer x :
    cutVelocity j L x = gaussian L x • outerRawVelocity j L x := by
  unfold cutVelocity gaussian outerRawVelocity
  simp [smul_smul, profile_mul_outerCutoff]
theorem periodic_cutoff_amplitude p
    (hp : profileRadius h p ∈
      Ioo (leftRadius nominal) (rightRadius nominal))
    Y :
    periodicGaussian j L Y • uncutAmplitude j L p Y = commonAmplitude j L p Y := by
  unfold uncutAmplitude
  rw [← tsum_const_smul'']
  congr 1
  ext k
  rw [attachedRawVelocity, nativeExtension_inside _ hp, ← map_smul, cutVelocity_eq_outer]
  by_cases hz : outerRawVelocity j L (nativeCopyArgument j L k (p, Y)) = 0
  simp [hz]
  simp [periodicGaussian, (periodicClock_germ _ _ (clockWindow_injective j L) k (z := (p, Y)) $ outerRawVelocity_core j L _ hz).self_of_nhds]
  exact .inl rfl
def outerRawPressure 
    (x : MeanPoint) : ℂ :=
  outerCutoff (pulseCoordinates L x).2 • rawPressure j L x
def attachedRawPressure :
    MeanPoint → ℂ :=
  nativeExtension nominal (outerRawPressure j L)
def uncutPressure 
    p Y :=
  ∑' k, attachedRawPressure j L (nativeCopyArgument j L k (p, Y))
theorem rawPressure_zero_of_velocity_zero j (L : Label B N0)
    x (hz : rawVelocity j L x = 0) : rawPressure j L x = 0 := by
  unfold rawPressure projectedPressure TangentProjection.pressureCoefficient
  simp_all [map_zero]
theorem preOuterVelocity_eq j :
    preOuterVelocity (preparedFor B N0)
      slots.radius_pos radialVector temporalVector j = rawVelocity j := by
  ext L x
  unfold rawVelocity preOuterVelocity baseVelocity primaryVelocity amplitude
  simp [spatialMask_eq, smul_smul]
  congr 1
  ring!
theorem bandVelocity_eq :
    bandVelocity (preparedFor B N0)
      slots.radius_pos radialVector temporalVector j L = outerRawVelocity j L := by
  ext
  rw [bandVelocity_eq_outer, preOuterVelocity_eq]
  rfl
theorem bandPressure_eq :
    bandPressure (preparedFor B N0)
      slots.radius_pos radialVector temporalVector j L = outerRawPressure j L := by
  ext
  rw [bandPressure_eq_outer, preOuterPressure, preOuterVelocity_eq]
  rfl
open PhaseJetBounds PolynomialJets ContinuousLinearMap in
theorem bandMask_jets {ι} {V : PhaseJetBounds.Domain ι SlowPoint}
    {r M qlo qhi lo hi} (hq : 0 < qlo) (hg : GeometryBounds V.carrier h r M qlo qhi lo hi) :
    PolynomialJets V (fun _ p ↦ dyadicProfile (normalizedCoordinates h p).1) :=
  WeightedJets.compact_comp
    (((normalizedCoordinates_jets hpos hhalf hq hg).polynomial (V := V)).clm $
      fst ℝ ℝ SlowBorelBase.Inner)
    isOpen_univ dyadicProfile_smooth.contDiffOn isCompact_Icc (subset_univ _)
    (Ioo_subset_Icc_self $ hg.q_range · · ·.1)

variable (B N0)
open LeadingStressWeights PhaseJetBounds ContinuousLinearMap in
theorem preOuterVelocity_jets :
    (nativeDomain (preparedFor B N0)).Jets
      (bandWeight (preparedFor B N0) slots.radius_pos j (1 / 2))
      $ preOuterVelocity (preparedFor B N0)
        slots.radius_pos radialVector temporalVector j := by
  let d := choice B N0
  have hg := nativeSlow_geometry d.prepared
  unfold bandWeight
  simp only [← sqrt_eq_rpow, mul_assoc]
  refine (primaryVelocity_jets (V := nativeDomain d.prepared) _ (fun _ ↦ rfl) (pulseCoordinates_jets _ slots.radius_pos) (pulseCoordinates_mem _)
    (preparedPrefactor_jets _ _ _ _) (nativeTarget_jets _ profile.fullTrueCone)
    (nativeMask_jets _) (fun L x ⟨hx, _⟩ ↦ by
        rw [movingWeight_eq _ (hg.time L _ hx)
          $ (geometryRadius_pos _ _).trans_le $ hg.radius L _ hx]
        apply ActiveAnnulusWeight.radialWeight_pos
        simpa [leftEdge, rightEdge, exp_log $ activeLeft_pos _, exp_log $ activeRight_pos _]
          using hg.x_range L _ hx)
    d.detGap_pos d.inverseLower_pos ?_ j).polynomial_smul
    $ by
    have := ((bandMask_jets (half_pos (standardSlowRegion hpos hhalf).qlo_pos) hg).comp_family
      (nativeSlow_jets _) (fun _ ↦ rfl) fun _ _ ↦ .left).mul_unit $ (PolynomialJets.linear (D := nativeDomain d.prepared) ((fst ℝ ℝ ℝ).comp $ snd ℝ _ _)
        (le_max_left 1 _) (m := 0) fun L x hx ↦ by
          simpa using (abs_lt.mpr hx.2.1).le.trans $ le_max_right _ _).compact_comp isOpen_univ (gridMask_smooth slots.radius 0).contDiffOn
        isCompact_Icc (subset_univ _) fun L x hx ↦ Ioo_subset_Icc_self hx.1.2.1
    simp [normalizedCoordinates_eq] at this ⊢
    exact this
  rintro L x ⟨⟨h1, h2⟩, -⟩
  have hs := (nativeStrip_mem ..).mp h2
  exact d.covariance _ _ (AlignedProfileSpectralCone.reference_of_coordinates hs.1.1
    (nativeStrip_radius h2).le (Ioo_subset_Icc_self hs.1.2)
    (Ioo_subset_Icc_self (nativeStrip_active h2).1)) h1
theorem attachedRawVelocity_regular :
    (radialDomain (preparedFor B N0)).Jets
      (bandWeight (preparedFor B N0) slots.radius_pos j (1 / 2))
      (fun L : Label B N0 ↦ attachedRawVelocity j L) ∧
    ∀ L : Label B N0, SmOn (attachedRawVelocity j L) nativeSlowDomain :=
  nativeExtension_regular _ _ j (preOuterVelocity_jets ..)
    (fun _ _ ↦ preOuterVelocity_eq j ▸ rfl)
    fun L _ hx hn ↦ bandVelocity_eq j L ▸ (band_pair_regular _ _ _ _ (closedCone B N0) j L hx hn).1
theorem attachedRawPressure_regular :
    (radialDomain (preparedFor B N0)).Jets
      (bandWeight (preparedFor B N0) slots.radius_pos j 1)
      (fun L : Label B N0 ↦ attachedRawPressure j L) ∧
    ∀ L : Label B N0, SmOn (attachedRawPressure j L) nativeSlowDomain := by
  have hp := phasePressure_carrier_jets
    (V := nativeDomain $ preparedFor B N0)
    (phases B N0 j) (fun _ ↦ rfl)
    (clockReadout_jets _ slots.radius_pos)
    (fun L x hx ↦ ⟨hx.1.1, (phases B N0 j).interval L ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩)
    (preOuterVelocity_jets B N0 j) h cellBand
  refine nativeExtension_regular _ _ j ?_
    (fun L _ ↦ bandPressure_eq j L ▸ bandPressure_eq_outer ..)
    (fun L _ hx hn ↦ bandPressure_eq j L ▸ (band_pair_regular _ _ _ _ (closedCone B N0) j L hx hn).2)
  unfold bandWeight at hp ⊢
  simpa only [rpow_one, ← sqrt_eq_rpow, ← mul_assoc, mul_self_sqrt (epsilon_pos h _).le] using! hp
theorem attachedRawVelocity_smooth (L : Label B N0) :
    SmOn (attachedRawVelocity j L) nativeSlowDomain :=
  (attachedRawVelocity_regular B N0 j).2 L
end
section
variable {L : Label B N0} {x}
theorem attachedRawVelocity_core j
    (hx : attachedRawVelocity j L x ≠ 0) : x.2 ∈ (clockWindow L).core :=
  outerRawVelocity_core j L x $ by
    unfold attachedRawVelocity nativeExtension extension at hx
    simp_all
theorem attachedComplexVelocity_core {j}
    (hx : CurlClassBoundsComplexify (attachedRawVelocity j L x) ≠ 0) :
    x.2 ∈ (clockWindow L).core :=
  attachedRawVelocity_core j fun hz ↦ hx $ by simp [hz]
theorem attachedRawPressure_core {j}
    (hx : attachedRawPressure j L x ≠ 0) : x.2 ∈ (clockWindow L).core :=
  outerRawVelocity_core j L x fun hz ↦ hx $ by
    rcases smul_eq_zero.mp hz with h | h <;>
      simp [attachedRawPressure, nativeExtension, extension, outerRawPressure, h, rawPressure_zero_of_velocity_zero]
end
def copyCells (j : Fin 2) (L : Label B N0) :
    Cells MeanPoint Frequency :=
  nativeCells continuous_snd (fun _ ↦ geometry j L) (fun _ ↦ (clockWindow L).core)
    (fun _ ↦ (clockWindow L).core_compact)
    (fun _ ↦ (clockWindow_injective j L).mono $ image_mono (clockWindow L).core_subset_outer)
/-- All readouts of an attached field use the same copy cells. -/
theorem nativeCopy_support {E : Type*} [Zero E] {j : Fin 2} {L : Label B N0}
    {f : MeanPoint → E} (hf : ∀ x, f x ≠ 0 → x.2 ∈ (clockWindow L).core)
    k : support (f ∘ nativeCopyArgument j L k) ⊆ (copyCells j L).carrier 0 k :=
  fun _ ↦ hf _
def standardRegion : LocalSignedRequestSlowRegion $ 2 * h :=
  standardSlowRegion outgoing.h_pos outgoing.h_lt_half
section
variable (x : MeanPoint)
abbrev physicalPosition : SlowPoint := absoluteSlow h (ChartScalesQ n) x.1
def physicalScale :=
  ChartScalesQ n * coordinateQ (2 * h) x.slowPair
end
abbrev standardStrip := nativeStrip nominal standardRegion
def activeLabels (U : LocalSignedRequestSlowRegion $ 2 * h) (B N0 n : ℕ) :
    Finset $ Label B N0 × Fin 2 := by
  classical
  exact ((labels (D h) (geometryBound nominal U) n).preimage
    label (label_injective nominal).injOn).product univ
theorem mem_activeLabels U n
    L j :
    (L, j) ∈ activeLabels U B N0 n ↔ label L ∈
      labels (D h) (geometryBound nominal U) n := by
  unfold activeLabels
  simp
theorem physicalPosition_bound U n
    (hx : x ∈ (nativeStrip nominal U).domain) :
    ∀ j, |slowCoord (physicalPosition n x) j| ≤ geometryBound nominal U := open ChartScales in by
  have hb := (native_geometry ..).bounded () _
    hx
  have hq := Q_le_one n
  intro j
  fin_cases j
  all_goals
    simp [Prod.norm_def, abs_of_pos, Q_pos n, rpow_pos_of_pos] at *
    refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans $ by tauto
  exacts [sqrt_le_one.mpr hq, hq, rpow_le_one (Q_pos n).le hq $ sub_nonneg_of_le hhalf.le]
theorem activeLabels_cover {x}
    (hx : x ∈ standardStrip.domain)
    L j
    (hm : (physicalScale n x, physicalPosition n x) ∈
      PhysicalWaveSum.labelRegion (D h)
        (signedLabel (label L) j)) :
    (L, j) ∈ activeLabels standardRegion B N0 n := open PhysicalWaveSum in by
  have hq := ((nativeStrip_mem ..).mp hx).1.2
  have := Q_pos n
  have h1 := L.val.property.1
  have hp := mul_pos this $ hq.1.trans' one_half_pos
  have ⟨n1, n2⟩ := logCoordinate_in_band hp (n := n) (by nlinarith [hq.1]) $ by nlinarith [hq.2]
  have ⟨k1, k2⟩ := (labelRegion_band hm).elim $ logCoordinate_in_band hp
  dsimp [signedLabel, label] at *
  refine (mem_activeLabels ..).mpr $ mem_biUnion.mpr ⟨_, mem_insert_of_mem
    $ mem_Icc.mpr ⟨max_le h1 $ tsub_le_iff_right.mpr ?_, ?_⟩, mem_image_of_mem _ $
    grid_mem_of_box h1 (physicalPosition_bound standardRegion n hx)
    $ physicalSlowMask_tsupport_subset_physicalBox _ h1 _ false hm.2⟩
  all_goals rify; linarith
variable (j : Fin 2) (L : Label B N0) (n : ℕ)
open ContinuousLinearMap in
def nativeSlow : LinR MeanPoint SlowPoint :=
  (MeanChartCompatibility.slowChart h (Q_pos $ cellBand L)).symm.toContinuousLinearMap.comp
    (fst ℝ SlowPoint R2)
abbrev nativeParameter := PhysicalParticularWave.parameterChange h (ChartScalesQ n) (ChartScalesQ $ cellBand L)
variable (x : MeanPoint)
theorem nativeSlow_apply : nativeSlow L x =
  (x.1.1 / sqrt (ChartScalesQ $ cellBand L),
    (x.1.2.1 / ChartScalesQ (cellBand L),
      x.1.2.2 / ChartScalesQ (cellBand L) ^ D h)) := rfl
open PhysicalParticularWave in
theorem nativeSlow_toAbsolute_eq_slowChange x :
    nativeSlow L (toAbsolute n x) = nativeParameter L n x.1 :=
  (MeanChartCompatibility.slowChart h (Q_pos _)).symm_apply_eq.mpr
    (MeanChartCompatibility.absoluteSlow_change (Q_pos _) h x.1).symm

abbrev absoluteCopyPoint (k : Frequency) : MeanPoint :=
  (nativeSlow L x, (geometry j L).coordinates k x.2)
def chartCopyPoint k x :=
  absoluteCopyPoint j L (toAbsolute n x) k
def absoluteCopyLinear : LinR MeanPoint MeanPoint :=
  (nativeSlow L).prod ((geometry j L).coordinateLinear.comp (ContinuousLinearMap.snd ℝ SlowPoint R2))
abbrev chartCopyLinear : LinR MeanPoint MeanPoint :=
  (absoluteCopyLinear j L).comp (toAbsolute n).toContinuousLinearMap
theorem chartCopyPoint_affine k x :
    chartCopyPoint j L n k x = chartCopyLinear j L n x + chartCopyPoint j L n k 0 := by
  rw [chartCopyPoint, absoluteCopyPoint, Geometry.coordinates_eq_affine]
  simp [chartCopyPoint, absoluteCopyLinear, add_comm]

theorem chartCopyPoint_smooth k : Sm (chartCopyPoint j L n k) :=
  funext (chartCopyPoint_affine j L n k) ▸ (chartCopyLinear ..).contDiff.add contDiff_const
def absoluteAmplitude :
    ComplexVector :=
  ChartScalesQ (cellBand L) ^ (-A h) •
    uncutAmplitude j L (nativeSlow L x) x.2
def absolutePressure :=
  ChartScalesQ (cellBand L) ^ (-(2 * A h)) •
    uncutPressure j L (nativeSlow L x) x.2
def absolutePhase (x : WavePoint) :=
  (angularMode (preparedFor B N0) j L : ℝ) * x.2 +
    ChartScales.carrier h (cellBand L) * periodicPhase j L (nativeSlow L x.1) x.1.2
def chartCoefficients :
    LinearWaveBounds.WaveCoefficients WavePoint where
  radius _ x := x.1.1.1
  radialBase n x := radialBase certificate modulation upper B n x.1
  frequencyBase n x := frequencyBase certificate modulation upper B n x.1
  axialBase n x := axialBase certificate modulation upper B n x.1
  phase n x := absolutePhase j L (absoluteChart n x) / ChartScales.carrier h n
  amplitude n x := ChartScalesQ n ^ A h • absoluteAmplitude j L (toAbsolute n x.1)
  pressure n x := ChartScalesQ n ^ (2 * A h) • absolutePressure j L (toAbsolute n x.1)
  frequency n := (ChartScales.carrier h n : ℝ)
abbrev signedCoefficients (l : Label B N0 × Fin 2) :=
  chartCoefficients l.2 l.1
def chartCutoff (x : WavePoint) :=
  periodicGaussian j L (toAbsolute n x.1).2
abbrev primaryChartStrip (U : LocalSignedRequestSlowRegion $ 2 * h) :=
  HarmonicWaveInteraction.productStrip $ nativeStrip nominal U

section
open LinearWaveBounds
variable (U : LocalSignedRequestSlowRegion $ 2 * h) (j : Fin 2) (L : Label B N0)
def chartExact :=
  (chartCoefficients j L).corrected (primaryChartStrip U)
    (commonDirections B) $ chartCutoff j L

def chartVelocity : ℕ → WavePoint → R3 :=
  fun n x i ↦ (vectorMode ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n)
    ((chartExact U j L).amplitude n) x i).re

def chartTangentVelocity : ℕ → WavePoint → R3 :=
  fun n x i ↦ (vectorMode ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n)
    (((chartCoefficients j L).withCutoff $ chartCutoff j L).amplitude n) x i).re

def chartPressure : ℕ → WavePoint → ℝ :=
  fun n x ↦ (mode ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n)
    (((chartCoefficients j L).withCutoff $ chartCutoff j L).pressure n) x).re

def chartExcluded : ℕ → WavePoint → R3 :=
  fun n x i ↦ (vectorMode ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n)
    (excludedSlotError (commonDirections B) (chartCutoff j L)
      (chartCoefficients j L).amplitude 0 n) x i).re

def chartGood :=
  (chartCoefficients j L).constructedGood (primaryChartStrip U)
    (commonDirections B) $ chartCutoff j L

def chartGoodField : ℕ → WavePoint → R3 :=
  fun n x i ↦ (vectorMode ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n)
    (chartGood U j L n) x i).re

def chartLinearResidual : ℕ → WavePoint → R3 :=
  fun n x i ↦ ((chartExact U j L).harmonicResidual (primaryChartStrip U)
    (commonDirections B) n x i).re

theorem chartVelocity_tsupport n :
    tsupport (chartVelocity U j L n) ⊆
      tsupport (((chartCoefficients j L).withCutoff $ chartCutoff j L).amplitude n) :=
  (closure_mono (t := support ((chartExact U j L).amplitude n)) fun x hx ha ↦ by simp_all [chartVelocity, vectorMode, mode, funext_iff]).trans
    ((tsupport_add _ _).trans $ union_subset subset_rfl $ (tsupport_smul_subset_right _ _).trans
      $ (tsupport_smul_subset_right _ _).trans $ (CurlClassBounds.cylindricalCurl_tsupport_subset ..).trans
        $ closure_mono fun x hx ha ↦ by simp_all)
end
theorem chartCoefficients_frequency_pos :
    0 < (chartCoefficients j L).frequency n :=
  carrier_frequency_pos $ epsilon_pos h n
theorem chartCoefficients_phase x :
    (chartCoefficients j L).frequency n * (chartCoefficients j L).phase n x =
      absolutePhase j L (absoluteChart n x) :=
  mul_div_cancel₀ _ (chartCoefficients_frequency_pos ..).ne'
theorem chartCoefficients_angular band :
    AngularDataAt (chartCoefficients j L) (commonDirections B) (chartCutoff j L) band := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    ⟨(angularMode (preparedFor B N0) j L : ℝ) /
      ChartScales.carrier h band, fun x t ↦ ?_⟩, ?_, ?_, ?_⟩
  all_goals simp [directions, chartCoefficients, chartCutoff, absolutePhase, Invariant, ↓directions_radial, liftDirection]
  ring
theorem chartCoefficients_carrier x :
    carrier ((chartCoefficients j L).frequency n) ((chartCoefficients j L).phase n) x =
      carrier 1 (absolutePhase j L) (absoluteChart n x) :=
  PhysicalGraphBounds.character_eq_of_mul_eq $ by simp [chartCoefficients_phase]
variable (x : WavePoint)
def absoluteTangent : R3 :=
  fun i ↦ (vectorMode 1 (absolutePhase j L)
    (fun z ↦ periodicGaussian j L z.1.2 • absoluteAmplitude j L z.1) x i).re
def absolutePressureMode :=
  (mode 1 (absolutePhase j L)
    (fun z ↦ periodicGaussian j L z.1.2 • absolutePressure j L z.1) x).re
theorem piece_tangent_representation
    j (L : Label B N0) n x :
    chartTangentVelocity j L n x =
      ChartScalesQ n ^ A h • absoluteTangent j L (absoluteChart n x) := by
  ext
  simp [chartTangentVelocity, vectorMode, mode,
    LinearWaveBounds.WaveCoefficients.withCutoff, chartCoefficients_carrier]
  simp [absoluteTangent, vectorMode, mode, chartCutoff, chartCoefficients]
  ring
theorem piece_pressure_representation
    j (L : Label B N0) n x :
    chartPressure j L n x =
      ChartScalesQ n ^ (2 * A h) * absolutePressureMode j L (absoluteChart n x) := open LinearWaveBounds in by
  simp [chartPressure,
    WaveCoefficients.withCutoff, mode, chartCoefficients_carrier]
  simp [absolutePressureMode, mode, chartCutoff, chartCoefficients]
  ring
def nativePhase :=
  PhaseCalculus.phase (ChartScales.epsilon h (cellBand L))
    ((phases B N0 j).phase.p L) ((phases B N0 j).phase.pz L) ((phases B N0 j).phase.x0 L)
    ((phases B N0 j).phase.F L) $ (phases B N0 j).phase.G L
theorem chart_copy_phase_germ k {x}
    (hc : (chartCopyPoint j L n k x.1).2 ∈ (clockWindow L).core) :
    (chartCoefficients j L).phase n =ᶠ[𝓝 x] fun y ↦
      (ChartScales.carrier h (cellBand L) : ℝ) / (ChartScales.carrier h n : ℝ) *
        nativePhase j L (chartCopyPoint j L n k y.1, y.2) := by
  filter_upwards [(periodicClock_germ _ _
    (clockWindow_injective j L) k hc).comp_tendsto ((toAbsolute n).continuous.comp continuous_fst).continuousAt] with y hy
  dsimp only [chartCoefficients, absoluteChart_apply, absolutePhase, periodicPhase,
    phase, nativePhase, chartCopyPoint, comp_apply] at hy ⊢
  rw [hy, ← carrier_mul_phase_p _ slots.radius_pos j L,
    show (phases B N0 j).phase.epsilon L = ChartScales.epsilon h (cellBand L) from rfl]
  simp only [phases]
  ring
variable (hi : index h n ≤ ChartScales.nativeIndex h (cellBand L))
include hi
theorem chart_nativePoint
    k x :
    chartCopyPoint j L n k x =
      (nativeParameter L n x.1,
        (chartGeometry n j L).coordinates k x.2) :=
  Prod.ext (nativeSlow_toAbsolute_eq_slowChange L n x)
    (chartGeometry_coordinates n j L hi k _)

end ActualPrimary
end CorrectionInitialization

open CorrectionInitialization.ActualPrimary (preparedFor preparedDomain signedCoefficients)

-- === NavierStokes.ActualPrimaryCoherence ===
open CorrectionInitialization.ActualPrimary
namespace ActualPrimaryCoherence
open CorrectionInitialization HarmonicWaveInteraction PhysicalCurlCovariance PhysicalParticularWave PhysicalResidualBridge PhysicalResidualNaturality
open ActualSignedGeometry (nativeCutoff_nonzero_mem profileRadius_slowChange nativeDomain)
open BaseChartJets (normalizedCoordinates_q_pos normalizedCoordinates_smoothAt cellBand)
open BaseContextAssembly hiding context
open ChartScales (Q_pos Lambda Q nativeIndex radialExponent)
open Complex (I reCLM)
open CoordinateAlgebra (D A)
open CurlClassBounds (CylindricalGeometry complexify curlRemainder coefficient cylindricalCurl normalCoefficient_contDiffOn phaseNormal_contDiffOn_of_fields realizedCoefficient_contDiffOn realizedCoefficient)
open GaugeStateCoherence
open PhysicalCurlCovariance.ScaledGraph (radialCurve)
open PhysicalResidualBridge.ScaledGraph (radius axial)
open HarmonicResidual (angularDirection)
open PrimaryGeometryAssembly (angularMode_ne_zero angularMode)
open Prod (fst_add snd_add)

open CommonBaseContext (context coverPower_radial coverPower_temporal fastCoefficient operators)
open ContinuousLinearEquiv (apply_symm_apply)
open LinearWaveBounds.GraphDirections (fastField)
open RadialPullback SignedWaveUpdate
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- A chart preserves the cylindrical spatial frame up to its radius scale. -/
structure SpatialFrameEquiv (e : EquivR E F) (l : ℝ) (r : E → ℝ) (R : F → ℝ)
    (Sr Sth Sz : E → E) (Vr Vth Vz : F → F) : Prop where
  scale_ne : l ≠ 0
  radius : ∀ x, R (e x) = l * r x
  radial : ∀ x, e (Sr x) = l • Vr (e x)
  angular : ∀ x, e (Sth x) = Vth (e x)
  axial : ∀ x, e (Sz x) = l • Vz (e x)

namespace SpatialFrameEquiv
variable {e : EquivR E F} {l r R Sr Sth Sz Vr Vth Vz}
    (H : SpatialFrameEquiv e l r R Sr Sth Sz Vr Vth Vz)
include H
theorem normal b Φ x :
    phaseNormal r Sr Sth Sz (fun y ↦ b * Φ (e y)) x =
      (b*l) • phaseNormal R Vr Vth Vz Φ (e x) := by
  have := along_pull e b l Sr Vr Φ x $ H.radial x
  have := along_pull e b 1 Sth Vth Φ x $ by simpa using H.angular x
  have := along_pull e b l Sz Vz Φ x $ H.axial x
  have := H.scale_ne
  ext i
  fin_cases i <;> simp_all [phaseNormal, H.radius]
  field_simp

theorem scaledCoefficient b c Φ a x :
    coefficient r Sr Sth Sz (fun y ↦ b * Φ (e y)) (fun y ↦ c • a (e y)) x =
      (c / (b*l)) • coefficient R Vr Vth Vz Φ a (e x) := by
  unfold coefficient
  rw [H.normal]
  simp [CurlClassBounds.normalCoefficient, CurlClassBounds.normalCross, smul_smul, norm_smul]
  grind

theorem curl c (a : F → ComplexVector) x :
    cylindricalCurl r Sr Sth Sz (fun y ↦ c • a (e y)) x =
      (c*l) • cylindricalCurl R Vr Vth Vz a (e x) := by
  have hd1 i := along_pull e c l Sr Vr (a · i) x $ H.radial x
  have hd2 i := along_pull e c 1 Sth Vth (a · i) x $ by simpa using H.angular x
  have hd3 i := along_pull e c l Sz Vz (a · i) x $ H.axial x
  ext i
  fin_cases i <;> simp_all [cylindricalCurl, H.radius]
  all_goals field_simp [H.scale_ne]

theorem realized {b K L} (hb : b ≠ 0) (hK : K ≠ 0) (hKL : K*b = L)
    (c : ℝ) Φ (a : F → ComplexVector) x :
    realizedCoefficient K r Sr Sth Sz
      (fun y ↦ b * Φ (e y)) (fun y ↦ c • a (e y)) x =
      c • realizedCoefficient L R Vr Vth Vz Φ a (e x) := by
  have := H.scale_ne
  simp only [realizedCoefficient, funext $ H.scaledCoefficient b c Φ a,
    curlRemainder, H.curl, smul_add, smul_comm I, smul_smul,
    show 1/K * (c/(b*l)*l) = c * (1/L) by grind]
end SpatialFrameEquiv
section
variable (n : ℕ)
def absoluteRadial (x : WavePoint) : WavePoint :=
  (((1,(0,0)), radialJacobian (radialExponent h) x.1.1.1 • radialVector), 0)
def absoluteAxial (_ : WavePoint) : WavePoint := (((0,(0,1)),0),0)
def absoluteFast (_ : WavePoint) : WavePoint := (((0,(0,0)),temporalVector),0)
omit n in
theorem cover_inverse_eigenvector i (a : ℝ) {r} v
    (h : coverPower i v = r • v) :
    (coverPower i).symm ((r * a) • v) = a • v :=
  (coverPower i).injective $ by rw [apply_symm_apply, map_smul, h, smul_smul, mul_comm]
end
section
variable (B) (n : ℕ)
theorem chart_radial :
    (commonDirections B).radialField n =
      (commonGraph (Q n) h $ CommonWindow.index h n).radial :=
  directions_radial (commonContext B) n
theorem chart_axial U :
    (commonDirections B).axialField (productStrip $ nativeStrip nominal U) n =
      (commonGraph (Q n) h $ CommonWindow.index h n).axial :=
  directions_axial rfl
end
section
variable (B n : ℕ)
theorem absoluteChart_radial (x : WavePoint) :
    absoluteChart n ((commonDirections B).radialField n x) =
      sqrt (Q n) • absoluteRadial (absoluteChart n x) := by
  simp only [chart_radial, ScaledGraph.radial, Prod.smul_mk,
    Prod.mk_add_mk, smul_zero, zero_add]
  change (toAbsolute n (_, (_ * _ * radialJacobian (radialExponent h) _) • radialVector), 0) = _
  rw [meanChart_apply, mul_assoc, cover_inverse_eigenvector _ _ radialVector $ coverPower_radial _, rpow_div_two_eq_sqrt _ (Q_pos n).le, ← MeanChartCompatibility.radialJacobian_scale (sqrt_pos.mpr $ Q_pos n)]
  simp [absoluteRadial, meanChart_apply, smul_smul]
theorem absoluteChart_axial U x :
    absoluteChart n ((commonDirections B).axialField
      (productStrip $ nativeStrip nominal U) n x) =
      sqrt (Q n) • absoluteAxial (absoluteChart n x) := by
  simp [chart_axial, meanChart_apply, absoluteAxial, axial, HarmonicResidual.liftDirection, commonGraph, show Q n ^ D h * Q n ^ h = sqrt (Q n) by
      rw [← rpow_add $ Q_pos n, sqrt_eq_rpow]
      unfold D
      ring]
theorem absoluteChart_fast (x : WavePoint) :
    absoluteChart n ((commonDirections B).fastField n x) =
      Q n ^ (1+h) • absoluteFast (absoluteChart n x) := by
  unfold fastField commonDirections directions commonContext context operators graphOperators fastCoefficient
  simp [meanChart_apply, cover_inverse_eigenvector _ _ _ $ coverPower_temporal _]
  aesop
end
theorem absoluteSpatialFrame (B n : ℕ) (U : SlowRegion (2*h)) :
    SpatialFrameEquiv (absoluteChart n) (sqrt (Q n)) ScaledGraph.radius ScaledGraph.radius
      ((commonDirections B).radialField n) (commonDirections B).angularField
      ((commonDirections B).axialField (productStrip $ nativeStrip nominal U) n)
      absoluteRadial angularDirection absoluteAxial :=
  ⟨(sqrt_pos.mpr $ Q_pos n).ne', fun _ ↦ rfl, absoluteChart_radial B n,
    fun _ ↦ by simp [angularDirection, directions], absoluteChart_axial B n U⟩
variable {B N0 : ℕ}
section
variable (j : Fin 2) (L : Label B N0)
def absoluteCutAmplitude (x : WavePoint) : ComplexVector :=
  periodicGaussian j L x.1.2 • absoluteAmplitude j L x.1
def absoluteExactAmplitude : WavePoint → ComplexVector :=
  realizedCoefficient 1 ScaledGraph.radius absoluteRadial angularDirection absoluteAxial
    (absolutePhase j L) $ absoluteCutAmplitude j L
section
variable (x : WavePoint)
def absoluteVelocity : R3 :=
  fun i ↦ (vectorMode 1 (absolutePhase j L) (absoluteExactAmplitude j L) x i).re
def absoluteGaussianCoefficient : ComplexVector :=
  along absoluteFast (periodicGaussian j L ·.1.2) x • absoluteAmplitude j L x.1
def absoluteGaussian : R3 :=
  fun i ↦ (vectorMode 1 (absolutePhase j L) (absoluteGaussianCoefficient j L) x i).re
end
theorem phase_representation (n : ℕ) :
    (chartCoefficients j L).phase n =
      fun x ↦ 1 / (ChartScales.carrier h n : ℝ) * absolutePhase j L (absoluteChart n x) := by
  simp [chartCoefficients, div_eq_inv_mul]
end
variable (U : SlowRegion (2*h))
section
variable (j : Fin 2)
section
variable (L : Label B N0)
section
variable (n : ℕ) (x : WavePoint)
theorem exactAmplitude_representation :
    (chartExact U j L).amplitude n x =
      Q n ^ A h • absoluteExactAmplitude j L (absoluteChart n x) :=
  have hk := (chartCoefficients_frequency_pos j L n).ne'
  (congrArg₂ (realizedCoefficient _ _ _ _ _ · · x) (phase_representation ..) (funext fun x ↦ show _ = _ • absoluteCutAmplitude j L (absoluteChart n x) from smul_comm ..)).trans $ (absoluteSpatialFrame B n U).realized
    (one_div_ne_zero hk) hk (mul_one_div_cancel hk) ..
theorem piece_velocity_representation :
    chartVelocity U j L n x =
      Q n ^ A h • absoluteVelocity j L (absoluteChart n x) := by
  funext i
  change ((chartExact U j L).amplitude n x i *
    carrier _ ((chartCoefficients j L).phase n) x).re = _
  rw [exactAmplitude_representation, chartCoefficients_carrier]
  simp [absoluteVelocity, vectorMode, mode]
  ring
theorem gaussianCoefficient_representation :
    LinearWaveBounds.excludedSlotError (commonDirections B) (chartCutoff j L)
      (chartCoefficients j L).amplitude 0 n x =
      Q n ^ (2 * A h + 1/2) • absoluteGaussianCoefficient j L (absoluteChart n x) := by
  have hd := along_pull _ 1 _ _ _ (periodicGaussian j L ·.1.2) x $ absoluteChart_fast B n x
  simp at hd
  open LinearWaveBounds in
  simp [excludedSlotError, GraphDirections.Dfast, chartCoefficients, absoluteGaussianCoefficient, smul_smul, A]
  erw [hd, mul_right_comm, ← rpow_add $ Q_pos n]
  ring_nf
theorem piece_excluded_representation :
    chartExcluded j L n x =
      Q n ^ (2 * A h + 1/2) • absoluteGaussian j L (absoluteChart n x) := by
  funext i
  simp [chartExcluded, vectorMode, mode, gaussianCoefficient_representation, chartCoefficients_carrier, absoluteGaussian]
  ring
end
section
variable (n m k : ℕ) (hi : CommonWindow.index h n + k = CommonWindow.index h m)
section
include hi
variable {n m k} in
theorem toAbsolute_bandChart (x : MeanPoint) :
    toAbsolute m (bandChartEquiv h n m k x) = toAbsolute n x := by
  simp only [meanChart_apply]
  refine Prod.ext (MeanChartCompatibility.absoluteSlow_change (Q_pos m) h x.1) ?_
  rw [chartEquiv_apply]
  apply (coverPower _).injective
  rw [apply_symm_apply, ← hi, Nat.add_comm,
    CommonCoverTransport.coverPower_add, apply_symm_apply]
theorem absoluteChart_bandChart x :
    absoluteChart m (cylinderChange h (Q_pos n) (Q_pos m) k x) =
      absoluteChart n x :=
  Prod.ext (toAbsolute_bandChart hi _) rfl
theorem piece_velocity_band x :
    chartVelocity U j L n x = bandVelocityScale h n m •
      chartVelocity U j L m (cylinderChange h (Q_pos n) (Q_pos m) k x) := by
  simp only [piece_velocity_representation, absoluteChart_bandChart n m k hi, smul_smul,
    bandVelocityScale, velocityWeight, ratioPower_rescale $ Q_pos m]
end
section
variable (x : WavePoint)
include hi
theorem piece_pressure_band :
    chartPressure j L n x =
      (bandVelocityScale h n m * bandVelocityScale h n m) *
        chartPressure j L m (bandChartEquiv h n m k x.1,x.2) := by
  simp only [piece_pressure_representation, absoluteChart_apply, toAbsolute_bandChart hi,
    ← mul_assoc, bandPressure_rescale]
theorem piece_excluded_band :
    chartExcluded j L n x =
      (bandVelocityScale h n m * bandVelocityScale h n m *
        bandScale n m) •
      chartExcluded j L m (cylinderChange h (Q_pos n) (Q_pos m) k x) := by
  simp only [piece_excluded_representation, absoluteChart_bandChart n m k hi, smul_smul, weight_source (Q_pos n) (Q_pos m), sourceWeight, ratioPower_rescale (Q_pos m)]
end
end
def positiveChart : Set WavePoint := {x | 0 < x.1.slowPair.1}
def positiveRadialChart : Set WavePoint := {x | 0 < x.1.1.1 ∧ 0 < x.1.slowPair.1}
theorem positiveChart_open : IsOpen positiveChart :=
  isOpen_lt continuous_const continuous_fst.fst.snd.fst
theorem positiveRadialChart_open : IsOpen positiveRadialChart :=
  (isOpen_lt continuous_const continuous_fst.fst.fst).inter positiveChart_open
section
variable {p : SlowPoint} (B n : ℕ)
theorem frequencySlow_smoothAt (hR : 0 < p.1) (hT : 0 < p.2.1) :
    SmAt (frequencySlow certificate modulation upper B n) p := (((physicalComponent_smoothAt certificate modulation upper B n 1 hT).comp (f := fun y ↦ (y, 0)) p (contDiffAt_id.prodMk contDiffAt_const)).div contDiffAt_fst hR.ne').congr_of_eventuallyEq $ by
      filter_upwards [continuousAt_fst.eventually_const_lt hR, continuousAt_snd.fst.eventually_const_lt hT] with y hyR hyT
      have hh := angularBase_physical certificate modulation upper B n
        (x := (y, 0)) hyT hyR
      simp_all [base, frequencyBase, frequencySlow, mul_comm, eq_div_iff hyR.ne']
theorem axialSlow_smoothAt (hT : 0 < p.2.1) :
    SmAt (axialSlow certificate modulation upper B n) p := ((physicalComponent_smoothAt certificate modulation upper B n 2 hT).comp p (contDiffAt_id.prodMk contDiffAt_const)).congr_of_eventuallyEq $ by
      filter_upwards [(isOpen_lt continuous_const continuous_snd.fst).mem_nhds hT] with y hyT
      exact axialBase_physical certificate modulation upper B n
        (x := (y, 0)) hyT
end
theorem uncutCopies_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : MeanPoint → E} (hf : SmOn f nativeSlowDomain)
    (hc : ∀ y, f y ≠ 0 → y.2 ∈ (clockWindow L).core) :
    SmOn (fun x : WavePoint ↦ copySum (fun k ↦ f ∘ nativeCopyArgument j L k)
      (nativeSlow L x.1, x.1.2)) positiveChart :=
  (copySum_smoothOn ((ActualPrimary.copyCells j L).locallyFinite 0) (nativeCopy_support hc)
    nativeSlowDomain_open fun k ↦ hf.comp
      (contDiffOn_fst.prodMk $ ((geometry j L).coordinates_contDiff k).comp_contDiffOn contDiffOn_snd)
      fun _ ↦ id).comp ((nativeSlow L).contDiff.fst'.prodMk contDiff_fst.snd).contDiffOn
      fun _ hx ↦ div_pos hx $ Q_pos _
theorem absoluteAmplitude_smooth :
    SmOn (absoluteAmplitude j L ·.1) positiveChart :=
  (uncutCopies_smooth j L (complexify.contDiff.comp_contDiffOn $ attachedRawVelocity_smooth B N0 j L)
    fun _ ↦ attachedComplexVelocity_core).const_smul _
theorem absoluteCutAmplitude_smooth :
    SmOn (absoluteCutAmplitude j L) positiveChart :=
  (periodicGaussian_smooth j L).snd'.fst'.contDiffOn.smul $ absoluteAmplitude_smooth j L
theorem absolutePhase_smooth :
    SmOn (absolutePhase j L) positiveRadialChart := by
  intro x hx
  have hT : 0 < (nativeSlow L x.1).2.1 := div_pos hx.2 $ Q_pos _
  have : SmAt ((phases B N0 j).phase.F L) $ nativeSlow L x.1 := frequencySlow_smoothAt B _ (div_pos hx.1 $ sqrt_pos.mpr $ Q_pos _) hT
  have : SmAt ((phases B N0 j).phase.G L) $ nativeSlow L x.1 := axialSlow_smoothAt B _ hT
  have := periodicClock_contDiff (geometry j L) $ clockWindow L
  unfold absolutePhase periodicPhase
  apply ContDiffAt.contDiffWithinAt
  fun_prop
def absoluteNormal (j : Fin 2) (L : Label B N0) : WavePoint → Space :=
  phaseNormal ScaledGraph.radius absoluteRadial angularDirection absoluteAxial $ absolutePhase j L
section
include L
theorem absoluteNormal_ne {x}
    (hx : x ∈ positiveRadialChart) : absoluteNormal j L x ≠ 0 := fun hz ↦
  div_ne_zero (Int.cast_ne_zero.mpr $ angularMode_ne_zero _ j L) hx.1.ne' $
    (congrArg (· / _) $ (show AffinePhase (0,1) _ $ absolutePhase j L by
    intro x t
    simp [absolutePhase]
    ring).directional_eq $ ((absolutePhase_smooth j L).contDiffAt_open positiveRadialChart_open hx).diffAt).symm.trans $ congrArg (· 1) hz
theorem absoluteExactAmplitude_smooth :
    SmOn (absoluteExactAmplitude j L) positiveRadialChart := by
  have ha := (absoluteCutAmplitude_smooth j L).mono (t := positiveRadialChart) fun _ hx ↦ hx.2
  refine realizedCoefficient_contDiffOn 1 positiveRadialChart_open
    (contDiffOn_fst.fst.fst.inv fun _ hx ↦ hx.1.ne') ?_ contDiffOn_const contDiffOn_const
    ha $ normalCoefficient_contDiffOn positiveRadialChart_open (phaseNormal_contDiffOn_of_fields positiveRadialChart_open contDiffOn_fst.fst.fst
      (fun _ hx ↦ hx.1.ne') ?_ contDiffOn_const contDiffOn_const
      (absolutePhase_smooth j L)) ha fun _ ↦ absoluteNormal_ne j L
  all_goals
    intro x hx
    unfold absoluteRadial radialJacobian
    fun_prop (disch := grind [positiveRadialChart])
def amplitudeRadius (x : WavePoint) :=
  profileRadius h $ nativeSlow L x.1
theorem absoluteAmplitude_zero_outside x (hx : amplitudeRadius L x ∉ Ioo (leftRadius nominal) (rightRadius nominal)) :
    absoluteAmplitude j L x.1 = 0 := by
  simp [absoluteAmplitude, uncutAmplitude, attachedRawVelocity, fun k ↦ nativeExtension_outside (x := absoluteCopyPoint j L x.1 k) (outerRawVelocity j L) hx]
section
variable {x : WavePoint}
private theorem absoluteCutAmplitude_zero_germ_outside
    (hT : x ∈ positiveChart)
    (hx : amplitudeRadius L x ∉ Icc (leftRadius nominal) (rightRadius nominal)) :
    absoluteCutAmplitude j L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [((continuousAt_fst.div (normalizedCoordinates_smoothAt hpos hhalf (div_pos hT $ Q_pos _)).continuousAt.fst.sqrt
    (sqrt_pos_of_pos $ normalizedCoordinates_q_pos hpos hhalf (div_pos hT $ Q_pos _)).ne').comp_of_eq
     ((nativeSlow L).continuous.comp continuous_fst).continuousAt rfl).eventually $ isClosed_Icc.compl_mem_nhds hx] with y hy
  simp [absoluteCutAmplitude, absoluteAmplitude_zero_outside j L y (hy ∘ mem_Icc_of_Ioo)]
theorem absoluteExactAmplitude_zero_germ_outside
    (hT : x ∈ positiveChart)
    (hx : amplitudeRadius L x ∉ Icc (leftRadius nominal) (rightRadius nominal)) :
    absoluteExactAmplitude j L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  simpa only [absoluteExactAmplitude, realizedCoefficient_zero] using
    realizedCoefficient_germ (absoluteCutAmplitude_zero_germ_outside j L hT hx) 1 ..
theorem absoluteVelocity_zero_germ_outside
    (hT : x ∈ positiveChart)
    (hx : amplitudeRadius L x ∉ Icc (leftRadius nominal) (rightRadius nominal)) :
    absoluteVelocity j L =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [absoluteExactAmplitude_zero_germ_outside j L hT hx] with y hy
  funext i
  simp [absoluteVelocity, vectorMode, mode, hy]
theorem amplitudeRadius_outside_nonpositive (hx : x.1.1.1 ≤ 0) :
    amplitudeRadius L x ∉ Icc (leftRadius nominal) (rightRadius nominal) := by
  intro hi
  exact (not_lt_of_ge $ (div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hx $ sqrt_nonneg _) $ sqrt_nonneg _))
    $ (leftRadius_pos nominal).trans_le hi.1
end
omit L in
theorem absoluteChart_positive n : MapsTo (absoluteChart n) positiveChart positiveChart :=
  fun _ hx ↦ mul_pos (Q_pos n) hx
theorem piece_smooth_of_radial {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    f {g : WavePoint → V} {c : ℝ} {n}
    (hf : SmOn f positiveRadialChart)
    (hz : ∀ x ∈ positiveChart,
      amplitudeRadius L x ∉ Icc (leftRadius nominal) (rightRadius nominal) → GermEq x f fun _ ↦ 0)
    (hrep : ∀ x, g x = c • f (absoluteChart n x)) :
    SmOn g positiveChart :=
  funext hrep ▸ (ContDiffOn.comp (fun x hx ↦ (if hr : 0 < x.1.1.1 then hf.contDiffAt_open positiveRadialChart_open ⟨hr, hx⟩
    else contDiffAt_const.congr_of_eventuallyEq $ hz x hx $ amplitudeRadius_outside_nonpositive L $ le_of_not_gt hr).contDiffWithinAt)
      (absoluteChart n).contDiff.contDiffOn $ absoluteChart_positive n).const_smul c
omit U in
theorem contDiffOn_realVector {a}
    (ha : SmOn a positiveRadialChart) :
    SmOn (fun x i ↦ (vectorMode 1 (absolutePhase j L) a x i).re) positiveRadialChart :=
  contDiffOn_pi.mpr fun i ↦
    reCLM.contDiff.comp_contDiffOn $ contDiffOn_mode 1 (absolutePhase_smooth j L) $ contDiffOn_pi.mp ha i
section
variable (n : ℕ)
theorem piece_exactAmplitude_smooth :
    SmOn ((chartExact U j L).amplitude n) positiveChart :=
  piece_smooth_of_radial L _ (absoluteExactAmplitude_smooth j L)
    (fun _ ↦ absoluteExactAmplitude_zero_germ_outside j L) $ exactAmplitude_representation U j L n
theorem piece_tangentVelocity_smooth :
    SmOn (chartTangentVelocity j L n) positiveChart :=
  piece_smooth_of_radial L (absoluteTangent j L)
    (contDiffOn_realVector j L $ (absoluteCutAmplitude_smooth j L).mono fun _ hx ↦ hx.2)
    (fun _ hx hr ↦ (absoluteCutAmplitude_zero_germ_outside j L hx hr).mono fun y hy ↦ by
      funext i
      change ((absoluteCutAmplitude j L y i) * _).re = 0
      simp [hy])
    (piece_tangent_representation j L n)
theorem absoluteGaussianCoefficient_smooth :
    SmOn (absoluteGaussianCoefficient j L) positiveChart := (contDiffOn_along positiveChart_open contDiffOn_const (periodicGaussian_smooth j L).snd'.fst'.contDiffOn).smul $ absoluteAmplitude_smooth j L
theorem amplitudeRadius_chart {x : WavePoint} (hT : 0 < x.1.slowPair.1) :
    amplitudeRadius L (absoluteChart n x) = x.1.1.1 / qLength (2*h) x.1.slowPair := by
  erw [amplitudeRadius, nativeSlow_toAbsolute_eq_slowChange, profileRadius_slowChange (Q_pos n) (Q_pos _) hT, profileRadius_ratio]
end
end
end
/- Affine copy coordinates shared by phase differentiation and the bounds on
the native velocity and pressure coefficients. -/
namespace CopyChart
open ContinuousLinearMap ChartScales LinearWaveBounds.GraphDirections PhaseCalculus
variable {B N0 : ℕ}
section
variable (j : Fin 2) (L : Label B N0)
theorem geometry_radial :
    (geometry j L).coordinateLinear radialVector =
      (Lambda ^ nativeIndex h (cellBand L), 0) :=
  ActualSignedGeometry.slot_coordinate_radial slots
    (signedLabel _ j) _
section
variable (n : ℕ)
def copyLinear : LinR WavePoint MeanPoint :=
  (chartCopyLinear j L n).comp meanProjection
section
variable (k)
section
variable (x : WavePoint)
def copyPoint := chartCopyPoint j L n k x.1
theorem copyPoint_affine :
    copyPoint j L n k x = copyLinear j L n x + copyPoint j L n k 0 :=
  chartCopyPoint_affine ..
end
theorem copyPoint_hasFDerivAt x :
    HasFDerivAt (copyPoint j L n k) (copyLinear j L n) x :=
  funext (copyPoint_affine j L n k) ▸ (copyLinear ..).hasFDerivAt.add_const _
theorem copyPoint_smooth : Sm $ copyPoint j L n k :=
  (chartCopyPoint_smooth j L n k).comp contDiff_fst
end
abbrev clockScale := clockWeight h (Q n) (Q $ cellBand L)
theorem copyLinear_fast x :
    copyLinear j L n ((commonDirections B).fastField n x) =
      (0,(0,clockScale L n)) := by
  change absoluteCopyLinear j L (absoluteChart n _).1 = _
  erw [absoluteChart_fast, map_smul]
  change _ • (_, (geometry j L).coordinateLinear temporalVector) = _
  erw [ActualSignedGeometry.slot_coordinate_temporal slots
        (signedLabel _ j)]
  simp [nativeSlow_apply, clockScale, clockWeight, ratioPower, timeCoefficient, div_eq_mul_inv, Tg_pos.ne', mul_left_comm, absoluteFast, signedLabel, cellBand]
abbrev radialScale := bandScale n (cellBand L)
theorem radialScale_pos : 0 < radialScale L n := bandScale_pos ..

section
variable (k : Frequency)
abbrev waveCopyLinear :=
  ((absoluteCopyLinear j L).prodMap (.id ℝ ℝ)).comp (absoluteChart n).toContinuousLinearMap

abbrev waveCopyPoint (x : WavePoint) : WavePoint := (copyPoint j L n k x, x.2)
theorem waveCopyLinear_angular x :
    waveCopyLinear j L n ((commonDirections B).angularField x) = eTheta := by
  simp [directions, eTheta, Prod.map]

theorem waveCopyLinear_axial
    U x :
    waveCopyLinear j L n ((commonDirections B).axialField
      (productStrip $ nativeStrip nominal U) n x) =
      (radialScale L n * epsilon h (cellBand L)) • eZ := by
  simp [↓absoluteChart_axial, absoluteCopyLinear, absoluteAxial, nativeSlow_apply,
    Prod.map, eZ, radialScale, ratioPower, epsilon, D, rpow_sub $ Q_pos _, sqrt_eq_rpow]
  field_simp
set_option maxHeartbeats 1200000 in
theorem waveCopyLinear_time (x : WavePoint) :
    waveCopyLinear j L n ((commonDirections B).timeField (productStrip $ nativeStrip nominal standardRegion) n x) =
      clockWeight h (Q n) (Q $ cellBand L) • (eV - epsilon h (cellBand L) • eT) := by
  let m := cellBand L
  have hF : waveCopyLinear j L n ((commonDirections B).fastField n x) = clockWeight h (Q n) (Q m) • eV := by
    change (copyLinear j L n ((commonDirections B).fastField n x), _) = _
    rw [copyLinear_fast]
    simp [eV, fastField, PrimaryResidualClass.directions, m]
  have hS : waveCopyLinear j L n eT = (Q n / Q m) • eT := by
    simp [waveCopyLinear, meanChart_apply, absoluteCopyLinear, nativeSlow_apply, eT, m, div_eq_mul_inv, Prod.map]
  change waveCopyLinear j L n ((commonDirections B).fastField n x - epsilon h n • eT) = _
  rw [map_sub, map_smul, hF, hS, smul_sub, smul_smul, smul_smul]
  congr 2
  simpa [epsilon, clockWeight, ratioPower, mul_comm] using ratioPower_balance (Q_pos n) (Q_pos m) 1 h
theorem copyPoint_radius x :
    (copyPoint j L n k x).1.1 = radialScale L n * x.1.1.1 :=
  congrArg Prod.fst (nativeSlow_toAbsolute_eq_slowChange L n x.1)
theorem copyPoint_time_pos {x} (hT : 0 < x.1.slowPair.1) :
    0 < (copyPoint j L n k x).1.2.1 :=
  div_pos (mul_pos (Q_pos n) hT) $ Q_pos _
end
theorem waveCopyLinear_radial x :
    let d := waveCopyLinear j L n ((commonDirections B).radialField n x)
    d.1.1 = radialScale L n • eR.1.1 ∧ d.1.2.2 = 0 ∧ d.2 = 0 := by
  simp only [waveCopyLinear, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  rw [absoluteChart_radial, map_smul]
  simp [absoluteCopyLinear, absoluteRadial, nativeSlow_apply, geometry_radial,
    radialScale, eR, ratioPower, sqrt_eq_rpow, div_eq_mul_inv]

theorem nativePhase_radial x {z : WavePoint}
    (hF : DfAt ((phases B N0 j).phase.F L) z.1.1)
    (hG : DfAt ((phases B N0 j).phase.G L) z.1.1) :
    fderiv ℝ (nativePhase j L) z (waveCopyLinear j L n ((commonDirections B).radialField n x)) =
      radialScale L n * fderiv ℝ (nativePhase j L) z eR := by
  obtain ⟨hR, hC, hA⟩ := waveCopyLinear_radial j L n x
  simp only [nativePhase, fderiv_phase_apply, hF, hG]
  rw [hR, hC, hA]
  simp [eR, -Prod.smul_mk] <;> ring

theorem phase_fderiv {k : Frequency} {x : WavePoint}
    (he : fderiv ℝ ((chartCoefficients j L).phase n) x =
      fderiv ℝ (fun y ↦ ((carrier h $ cellBand L : ℝ) / (carrier h n : ℝ)) *
        nativePhase j L (waveCopyPoint j L n k y)) x)
    (hF : DfAt ((phases B N0 j).phase.F L) (copyPoint j L n k x).1)
    (hG : DfAt ((phases B N0 j).phase.G L) (copyPoint j L n k x).1) w :
    fderiv ℝ ((chartCoefficients j L).phase n) x w =
      ((carrier h $ cellBand L : ℝ) / (carrier h n : ℝ)) *
        fderiv ℝ (nativePhase j L) (waveCopyPoint j L n k x) (waveCopyLinear j L n w) :=
  DFunLike.congr_fun (he.trans (((show DfAt (nativePhase j L) (waveCopyPoint j L n k x) by
      unfold DfAt nativePhase phase
      fun_prop).hasFDerivAt.comp x
    ((copyPoint_hasFDerivAt ..).prodMk hasFDerivAt_snd)).const_mul _).fderiv) w

theorem native_base_differentiable k {x} (hR : 0 < x.1.1.1) (hT : 0 < x.1.slowPair.1) :
    DfAt ((phases B N0 j).phase.F L) (copyPoint j L n k x).1 ∧
      DfAt ((phases B N0 j).phase.G L) (copyPoint j L n k x).1 :=
  have t := copyPoint_time_pos j L n k hT
  ⟨(frequencySlow_smoothAt B _ (copyPoint_radius j L n k x ▸ mul_pos (radialScale_pos L n) hR) t).diffAt,
    (axialSlow_smoothAt B _ t).diffAt⟩
def normalScale :=
  ((carrier h $ cellBand L : ℝ) / (carrier h n : ℝ)) *
    radialScale L n
theorem normalScale_pos : 0 < normalScale L n :=
  mul_pos (div_pos (chartCoefficients_frequency_pos 0 L _)
    $ chartCoefficients_frequency_pos 0 L _) $ radialScale_pos L n
section
variable (U : SlowRegion $ 2*h)
theorem normal_eq_copy_germ k {x}
    (hR : 0 < x.1.1.1) (hT : 0 < x.1.slowPair.1) (hc : (copyPoint j L n k x).2 ∈ (clockWindow L).core) :
    (chartCoefficients j L).normal (productStrip $ nativeStrip nominal U)
      (commonDirections B) n =ᶠ[𝓝 x]
      fun y ↦ normalScale L n • (phases B N0 j).phase.normal L (clockReadout $ copyPoint j L n k y) := by
  filter_upwards [(chart_copy_phase_germ j L n k hc).fderiv (𝕜 := ℝ),
    continuous_fst.fst.fst.continuousAt.eventually_const_lt hR,
    continuous_fst.fst.snd.fst.continuousAt.eventually_const_lt hT] with y hphase hyR hyT
  obtain ⟨hF, hG⟩ := native_base_differentiable j L n k hyR hyT
  have hd := phase_fderiv j L n hphase hF hG
  have hz := copyPoint_radius j L n k y
  have he : (phases B N0 j).phase.epsilon L = epsilon h (cellBand L) := rfl
  ext i
  fin_cases i
  all_goals
    simp only [LinearWaveBounds.WaveCoefficients.normal, HarmonicCalculus.phaseNormal, along, rDeriv, hd,
      nativePhase_radial j L n y (z := waveCopyPoint j L n k y) hF hG, waveCopyLinear_angular, waveCopyLinear_axial, map_smul, smul_eq_mul]
    simp [nativePhase, fderiv_phase_apply, PhaseJetBounds.PhaseFamily.normal,
      PhaseCalculus.phaseNormal, eR, eTheta, eZ, slowR, slowZ, clockReadout, clockProjection,
      show (chartCoefficients j L).radius n y = y.1.1.1 from rfl, hz, normalScale, hF, hG, he]
    <;> field_simp [(epsilon_pos h (cellBand L)).ne', hyR.ne', (radialScale_pos L n).ne']
end
end
end
end CopyChart

section
variable (k : Frequency)
def pointDeck : MeanPoint := (0, latticePoint k)
def chartDeck : WavePoint := (pointDeck k, 0)

end
theorem add_pointDeck k (x : MeanPoint) :
    x + pointDeck k = (x.1, x.2 + latticePoint k) := by aesop
section
open CommonWindow in
theorem native_copy_sum_periodic {L : Label B N0} {n} (hi : index h n ≤ nativeIndex h (cellBand L)) (f : Plane → E) Y k :
    (∑' a : Frequency, f ((geometry j L).coordinates a
      $ (coverPower $ index h n).symm (Y + latticePoint k))) =
    ∑' a : Frequency, f ((geometry j L).coordinates a
      $ (coverPower $ index h n).symm Y) := by
  rw [← (Equiv.addRight $ coverIndex (chartGeometry n j L).gap k).tsum_eq]
  simp [↓chartGeometry_coordinates n j L hi, Geometry.coordinates_deck]
section
variable (L : Label B N0)
section
variable (n : ℕ) (hi : CommonWindow.index h n ≤ nativeIndex h (cellBand L))
include hi
section
variable (k : Frequency) (x : WavePoint)
theorem chart_phase_periodic :
    (chartCoefficients j L).phase n (x + chartDeck k) = (chartCoefficients j L).phase n x := by
  have := native_copy_sum_periodic j hi fun z ↦ (clockWindow L).cutoff z * z.2
  unfold chartCoefficients absolutePhase periodicPhase chartDeck pointDeck
  simp_all [nativeSlow_apply, meanChart_apply, periodicClock, copySum]
theorem chart_amplitude_periodic :
    (chartCoefficients j L).amplitude n (x + chartDeck k) = (chartCoefficients j L).amplitude n x := by
  simp only [chartCoefficients, absoluteAmplitude, nativeSlow_apply, meanChart_apply, chartDeck, pointDeck, fst_add, snd_add, add_zero]
  exact congrArg (_ • _ • ·)
    $ native_copy_sum_periodic j hi (fun z ↦ complexify $ attachedRawVelocity j L (nativeSlow L $ toAbsolute n x.1, z)) _ k
theorem chart_pressure_periodic :
    (chartCoefficients j L).pressure n (x + chartDeck k) = (chartCoefficients j L).pressure n x := by
  simp only [chartCoefficients, absolutePressure, nativeSlow_apply, meanChart_apply, chartDeck, pointDeck, fst_add, snd_add, add_zero]
  exact congrArg (_ • _ • ·)
    $ native_copy_sum_periodic j hi (fun z ↦ attachedRawPressure j L (nativeSlow L $ toAbsolute n x.1, z)) _ k
theorem chart_cutoff_periodic :
    chartCutoff j L n (x + chartDeck k) = chartCutoff j L n x := congrArg (GaussianTailFlat.profile $ · / _) $ native_copy_sum_periodic j hi (fun z ↦ (clockWindow L).cutoff z * z.2) _ k
end
end
section
section
variable (n : ℕ) (hi : CommonWindow.index h n ≤ nativeIndex h (cellBand L)) (k : Frequency) (x : WavePoint)
include hi
open TranslationOn in
theorem piece_exactAmplitude_periodic :
    (chartExact U j L).amplitude n (x+chartDeck k) =
      (chartExact U j L).amplitude n x :=
  realizedCoefficient_translation isOpen_univ _
    (fun _ _ ↦ add_zero _) (fun _ _ ↦ (absoluteChart n).injective $ by
      simp only [absoluteChart_radial]
      unfold absoluteRadial chartDeck pointDeck
      simp [meanChart_apply])
    (const _) (const _)
    (fun y _ ↦ chart_phase_periodic j L n hi k y) (fun y _ ↦ congrArg₂ (· • ·) (chart_cutoff_periodic j L n hi k y) (chart_amplitude_periodic j L n hi k y)) x trivial
end
open PhaseEstimates PhaseJetBounds PrimaryODE.FrameData PrimaryPulseBounds in
theorem constructed_frame_normal {ι : Type} {D : Domain ι SlowPoint}
    {P : PhaseConstruction D} {i}
    {z} (hz : z ∈ (D.slot P.openV).carrier i) :
    (P.frame i).normal z = P.phase.normal i z := ofNormalLocal_normal $ (normal_lower_bounds (by grind [P.b_pos, P.B_bound i]) (P.K_unit i) (P.error_small i z hz) $ P.normal_close i z hz).2
section
variable {x : MeanPoint}
theorem native_pulse_tangent
    (hx : x ∈ (nativeDomain (preparedFor B N0)).carrier L) :
    ⟪(phases B N0 j).phase.normal L (x.1,x.2.2), cutVelocity j L x⟫_ℝ = 0 := by
  simp [cutVelocity, rawVelocity, inner_smul_right, PrimaryPulseBounds.normalizedPulse,
    ActualSignedGeometry.clockDiv_apply, length_sign,
    mul_div_cancel₀ _ ((phases B N0 0).L_pos L).ne']
  rw [← constructed_frame_normal ⟨hx.1.1, (phases B N0 j).interval L ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩, PrimaryODE.FrameData.ambient_tangent]
  simp
theorem cutVelocity_native_mem
    (hT : 0 < x.1.2.1)
    (hr : profileRadius h x.1 ∈
      Ioo (leftRadius nominal) (rightRadius nominal))
    (hne : cutVelocity j L x ≠ 0) :
    x ∈ (nativeDomain (preparedFor B N0)).carrier L := by
  apply nativeCutoff_nonzero_mem slots.radius_pos L hT hr
  simp_all [ActualSignedGeometry.nativeCutoff, cutVelocity, rawVelocity, PartitionedCovariance.amplitude, spatialMask_eq]
  tauto
theorem cutVelocity_core
    (hx : cutVelocity j L x ≠ 0) : x.2 ∈ (clockWindow L).core := outerRawVelocity_core j L x $ by simp_all [cutVelocity_eq_outer]
end
end
end
end
section
section
variable (L : Label B N0) (n : ℕ)
theorem chart_phase_smooth :
    SmOn ((chartCoefficients j L).phase n) positiveRadialChart := ((absolutePhase_smooth j L).comp (absoluteChart n).contDiff.contDiffOn $ by
      intro x hx
      exact ⟨mul_pos (sqrt_pos.mpr $ Q_pos n) hx.1,
        mul_pos (Q_pos n) hx.2⟩).div_const _
theorem chart_amplitude_smooth :
    SmOn ((chartCoefficients j L).amplitude n) positiveChart := ((absoluteAmplitude_smooth j L).comp (absoluteChart n).contDiff.contDiffOn
    $ absoluteChart_positive n).const_smul _
theorem chart_cutoff_smooth :
    Sm $ chartCutoff j L n :=
  (periodicGaussian_smooth j L).comp $ by fun_prop
theorem chart_pressure_smooth :
    SmOn ((chartCoefficients j L).pressure n) positiveChart :=
  (((uncutCopies_smooth j L ((attachedRawPressure_regular B N0 j).2 L) fun _ ↦
    attachedRawPressure_core).const_smul _).comp (absoluteChart n).contDiff.contDiffOn
      (absoluteChart_positive n)).const_smul _
theorem chart_cutPressure_smooth :
    SmOn (((chartCoefficients j L).withCutoff (chartCutoff j L)).pressure n) positiveChart :=
  (chart_cutoff_smooth ..).contDiffOn.smul $ chart_pressure_smooth j L n
theorem piece_domain_positive :
    (productStrip $ nativeStrip nominal U).domain ⊆
      positiveRadialChart :=
  fun x hx ↦ ⟨nativeStrip_radius hx, nativeStrip_time hx⟩
open ChartScales CopyChart in
theorem chart_copy_normal_germ k {x : WavePoint}
    (hp : (chartCopyPoint j L n k x.1).1 ∈ (preparedDomain B N0).carrier L)
    (hc : (chartCopyPoint j L n k x.1).2 ∈ (clockWindow L).core) :
    (chartCoefficients j L).normal (primaryChartStrip U) (commonDirections B) n =ᶠ[𝓝 x]
      fun y ↦ normalWeight (Q n) (Q $ cellBand L) (carrier h n) (carrier h $ cellBand L) •
        (phases B N0 j).phase.normal L (PhaseCalculus.clockReadout $ chartCopyPoint j L n k y.1) :=
  normal_eq_copy_germ j L n U k
    ((mul_pos_iff_of_pos_left $ radialScale_pos L n).mp $ copyPoint_radius j L n k x ▸ (preparedFor B N0).radius_pos L _ hp)
    ((mul_pos_iff_of_pos_left $ Q_pos n).mp $ (div_pos_iff_of_pos_right $ Q_pos _).mp hp.2) hc

end
open ContinuousLinearMap in
def chartRadiusLinear : LinR WavePoint ℝ :=
  (fst ℝ ℝ _).comp $ (fst ℝ _ _).comp $ fst ℝ _ ℝ
section
variable (B n : ℕ)
theorem piece_geometry :
    CylindricalGeometry positiveRadialChart (·.1.1.1)
      ((commonDirections B).radialField n)
      (fun _ ↦ (commonDirections B).angular)
      $ (commonDirections B).axialField
        (productStrip $ nativeStrip nominal U) n := by
  rw [chart_axial, chart_radial]
  intro x hx
  have := hx.1.ne'
  refine .of_radial_profile chartRadiusLinear (Vr := radialCurve _) _ _ this ?_ ?_ rfl ?_
  · unfold SmAt radialCurve ScaledGraph.radial HarmonicResidual.liftDirection GraphCalculus.radialSpeed
    fun_prop (disch := assumption)
  · simp [radialCurve, ScaledGraph.radial, HarmonicResidual.liftDirection, chartRadiusLinear]
  · simp [chartRadiusLinear]
end
section
variable (L : Label B N0)
section
variable (n : ℕ) {x : WavePoint}
open LinearWaveBounds.WaveCoefficients LocalizedCurlRealization ParticularWaveBounds in
theorem piece_tangent
    (hx : x ∈ positiveChart) :
    normalDot ((chartCoefficients j L).normal (primaryChartStrip U) (commonDirections B) n x)
      (((chartCoefficients j L).withCutoff $ chartCutoff j L).amplitude n x) = 0 := by
  dsimp [withCutoff, chartCoefficients, chartCutoff]
  by_cases hr : profileRadius h (nativeSlow L $ toAbsolute n x.1) ∈ Ioo (leftRadius nominal) (rightRadius nominal)
  · simp [absoluteAmplitude, smul_comm $ periodicGaussian j L _, periodic_cutoff_amplitude j L _ hr]
    by_cases hc : ∃ k, cutVelocity j L (absoluteCopyPoint j L (toAbsolute n x.1) k) ≠ 0
    · cases hc
      rename_i k hk
      have hcore := cutVelocity_core j L hk
      have hm := cutVelocity_native_mem j L (div_pos (mul_pos (Q_pos n) hx) $ Q_pos _) hr hk
      erw [(chart_copy_normal_germ U j L n k hm.1.1 hcore).self_of_nhds, commonAmplitude, tsum_eq_single k]
      simp [normalDot_real_smul, normalDot_complexify, inner_smul_left, chartCopyPoint, native_pulse_tangent j L hm]
      intro m hmk
      contrapose! hmk
      exact (ActualPrimary.copyCells j L).unique 0 m k _ (cutVelocity_core j L (hmk $ · ▸ map_zero _)) hcore
    · simp_all [commonAmplitude, normalDot]
  · erw [absoluteAmplitude_zero_outside j L (absoluteChart n x) hr]
    simp [normalDot]
theorem piece_normal_ne (hx : x ∈ positiveRadialChart)
    :
    (chartCoefficients j L).normal (primaryChartStrip U) (commonDirections B) n x ≠ 0 := by
  have hq := sqrt_pos.mpr $ Q_pos n
  erw [LinearWaveBounds.WaveCoefficients.normal, phase_representation, (absoluteSpatialFrame B n U).normal]
  exact smul_ne_zero (mul_ne_zero (one_div_ne_zero (chartCoefficients_frequency_pos j L n).ne') hq.ne') $
    absoluteNormal_ne j L ⟨mul_pos hq hx.1, mul_pos (Q_pos n) hx.2⟩
end
end
end
end
theorem chartPhase_split {B N0} j L n
    x θ :
    (chartCoefficients j L).frequency n * (chartCoefficients j L).phase n (x, θ) =
      (chartCoefficients j L).frequency n * (chartCoefficients j L).phase n (x, 0) +
        (PrimaryGeometryAssembly.angularMode (preparedFor B N0) j L : ℝ) * θ := by
  simp [chartCoefficients_phase, absolutePhase]
  ring
namespace InitialBlocks
variable (l : Label B N0 × Fin 2)
def phase n x :=
  (signedCoefficients l).phase n (x, 0)
def angularMode (_n : ℕ) :=
  PrimaryGeometryAssembly.angularMode (preparedFor B N0) l.2 l.1
def primaryBlock :=
  blockOfCoefficients (chartExact standardRegion l.2 l.1) $ angularMode l
def tangentBlock :=
  blockOfCoefficients
    ((signedCoefficients l).withCutoff $ chartCutoff l.2 l.1) $ angularMode l
def gaussianBlock :=
  ErrorHarmonics.gaussianBlock (commonDirections B) (chartCutoff l.2 l.1)
    (signedCoefficients l).amplitude 0 1 (signedCoefficients l).frequency
    (phase l) $ angularMode l
section
variable (n : ℕ)
theorem angularMode_ne_zero : angularMode l n ≠ 0 :=
  PrimaryGeometryAssembly.angularMode_ne_zero (preparedFor B N0) l.2 l.1
theorem phase_split x theta :
    (signedCoefficients l).frequency n * (signedCoefficients l).phase n (x, theta) =
      (signedCoefficients l).frequency n * phase l n x + (angularMode l n : ℝ) * theta :=
  chartPhase_split _ _ n x theta
end
theorem primaryBlock_represents :
    (primaryBlock l).oscillation = chartVelocity standardRegion l.2 l.1 ∧
      (primaryBlock l).oscillatoryPressure = chartPressure l.2 l.1 :=
  blockOfCoefficients_represents _ _
    (fun n ↦ invariant_eq_zeroSlice $ (chartCoefficients_angular l.2 l.1 n).corrected_amplitude
      (productStrip $ nativeStrip nominal standardRegion))
    (fun n ↦ invariant_eq_zeroSlice $ (chartCoefficients_angular l.2 l.1 n).corrected_pressure
      (productStrip $ nativeStrip nominal standardRegion)) $ phase_split l
theorem tangentBlock_represents :
    (tangentBlock l).oscillation = chartTangentVelocity l.2 l.1 :=
  (blockOfCoefficients_represents
    ((signedCoefficients l).withCutoff $ chartCutoff _ _) _
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) $ phase_split l).1
theorem gaussianBlock_represents :
    (gaussianBlock l).oscillation = chartExcluded l.2 l.1 := by
  funext n x i
  simpa [gaussianBlock, ErrorHarmonics.gaussianField, chartExcluded] using
    congrFun₃ (ErrorHarmonics.gaussianBlock_represents (commonDirections B) 1 _ _ _ _
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) $ phase_split l) n x i
end InitialBlocks
end ActualPrimaryCoherence
-- === NavierStokes.ActualPrimaryCovariance ===
namespace ActualPrimaryCovariance
open BaseChartJets BaseStressClasses CorrectionInitialization.CommonWindow SmoothLoop BaseContextAssembly PrimaryGeometryAssembly SlotGeometry PairData SlotColoring WeightedRadialPrimitive LinearWaveBounds MemClass WeightedJets ContinuousLinearMap StripData.Jets LeadingStressWeights ProfileSpectralCone PhysicalWaveSum PressureStream
open ChartScales (Q Q_le_one Q_pos epsilon epsilon_pos)

open Finset (mem_image mem_product mul_sum product_eq_sprod sum_congr sum_image sum_mul sum_product univ)
open SimilarityHomogeneity (chartQ chartQ_transition chartX forwardScalar_scale)
open SourcePair (actualAmplitude_eq actualVelocity_eq sourceMatrix_eq)
variable {B N0 : ℕ} (N : ℕ) (q : ℝ)
theorem wave_common {k} m (hk : k ≤ m) a f
    j phase Y theta :
    wave a m f j phase ((coverPower k).symm Y) theta =
      wave a (m - k) f j (phase $ (coverPower k).symm ·) Y theta := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  unfold wave covered
  simp [← coverPower_iterate, CommonCoverTransport.coverPower_add]
section
variable (j : Fin 2) (L : Label B N0) (p : SlowPoint)
def relativeLabel :=
  (cellBand L - (preparedFor B N0).N,
    (label L).2)
theorem relativeLabel_tail :
    tailLabel (preparedFor B N0).N (relativeLabel L) = label L := Prod.ext (Nat.sub_add_cancel L.property) rfl
theorem physicalTangentMode_eq_slot
    (hp : p ∈ (preparedDomain B N0).carrier L)
    Y theta :
    physicalTangentMode j L p Y theta = slotVelocity (sourcePair hp).pairData vectors_det
      (Q (cellBand L) ^ (-A h))
      (epsilon h $ cellBand L)
      (actualTarget modulation p)
      (similarityScale L p) (position L p) j Y theta := by
  rw [slotVelocity_outer_scale, physicalTangentMode, tangentMode_eq_source j L p hp,
    actualVelocity_eq]
variable (hm : spatialMask L p = 0) (Y : Plane)
include hm
theorem commonAmplitude_zero_of_mask : commonAmplitude j L p Y = 0 := by
  simp [commonAmplitude, cutVelocity, rawVelocity, hm, amplitude]
theorem physicalTangentMode_zero_of_mask theta :
    physicalTangentMode j L p Y theta = 0 := by
  funext i
  unfold physicalTangentMode tangentMode vectorMode mode
  simp_all [commonAmplitude_zero_of_mask]
end
section
variable (n : ℕ) {x : MeanPoint} {L : Label B N0}
def nativePoint (x : MeanPoint) (L : Label B N0) :=
  nativeSlow L $ toAbsolute n x
theorem nativePoint_time (hT : 0 < x.slowPair.1) (L : Label B N0) :
    0 < (nativePoint n x L).2.1 := div_pos (mul_pos (Q_pos n) hT) $ Q_pos _
theorem nativePoint_position x (L : Label B N0) :
    position L (nativePoint n x L) = physicalPosition n x :=
  (MeanChartCompatibility.slowChart h $ Q_pos _).apply_symm_apply _
section
variable (hT : 0 < x.slowPair.1) (L : Label B N0)
include hT
theorem nativePoint_profileRadius :
    profileRadius h (nativePoint n x L) =
      profileRadius h x.1 := by
  unfold nativePoint
  rw [nativeSlow_toAbsolute_eq_slowChange]
  exact ActualSignedGeometry.profileRadius_slowChange
    (Q_pos n) (Q_pos _) hT
theorem nativePoint_inner :
    (normalizedCoordinates h $ nativePoint n x L).2 =
      (normalizedCoordinates h x.1).2 := by
  unfold nativePoint
  rw [nativeSlow_toAbsolute_eq_slowChange]
  exact ActualSignedGeometry.normalized_inner_slowChange
    (Q_pos n) (Q_pos _) hT
theorem nativePoint_scale :
    similarityScale L (nativePoint n x L) = physicalScale n x := by
  rw [similarityScale, nativePoint, nativeSlow_toAbsolute_eq_slowChange, ← chartQ,
    chartQ_transition outgoing.h_pos outgoing.h_lt_half (Q_pos n) (Q_pos _) hT]
  field_simp [(Q_pos $ cellBand L).ne']
  rfl
theorem nativePoint_mask :
    spatialMask L (nativePoint n x L) = mask (D h)
      (label L) (physicalScale n x) (physicalPosition n x) :=
  nativePoint_scale n hT L ▸ nativePoint_position .. ▸ rfl
end
section
variable (B N0 n : ℕ)
def unsignedLabels : Finset $ Label B N0 := by
  classical
  exact (labels (D h)
    (geometryBound nominal standardRegion) n).preimage
      label (label_injective nominal).injOn
theorem activeLabels_product :
    activeLabels standardRegion B N0 n = (unsignedLabels B N0 n).product univ := rfl
end
theorem active_cover_le (hL : L ∈ unsignedLabels B N0 n) :
    index h n ≤ ChartScales.nativeIndex h (cellBand L) := by
  obtain ⟨hm, -⟩ := by simpa [labels, Prod.ext_iff, unsignedLabels] using hL
  exact index_le hm
def signedLabelOf (l : Label B N0 × Fin 2) :=
  signedLabel (label l.1) l.2
theorem signedLabelOf_injective : Injective $ signedLabelOf (B := B) (N0 := N0) := by
  rintro ⟨L, j⟩ ⟨M, k⟩ he
  cases label_injective nominal $ Prod.ext (congrArg (·.1) he) $ congrArg (·.2.1) he
  cases signedLabel_injective _ he
  rfl
def viewTangent x (l : Label B N0 × Fin 2)
    (Y : Plane) theta :=
  physicalTangentMode l.2 l.1 (nativePoint n x l.1)
    ((coverPower $ index h n).symm Y) theta
def partitionFactor B N0 n x :=
  ∑ L ∈ unsignedLabels B N0 n, spatialMask L (nativePoint n x L) ^ 2
variable (hx : x ∈ standardStrip.domain) (L : Label B N0)
include hx
theorem nativePoint_profileRadius_mem :
    profileRadius h (nativePoint n x L) ∈ Ioo (leftRadius nominal) (rightRadius nominal) :=
  nativePoint_profileRadius n (nativeStrip_time hx) L ▸ ((nativeStrip_mem ..).mp hx).2
theorem nativePoint_weight_pos :
    0 < movingWeight nominal (nativePoint n x L) :=
  zeta_pos _ _ $ logPosition_mem (leftRadius_pos nominal) $ nativePoint_profileRadius_mem n hx L
theorem nativePoint_reference
    (hm : spatialMask L (nativePoint n x L) ≠ 0) :
    nativePoint n x L ∈ PositiveRepresentatives.positivePart (referenceSet nominal) :=
  have hT := nativeStrip_time hx
  have t := nativePoint_time n hT L
  ⟨⟨by have := nativeStrip_radius hx; simp [nativePoint, nativeSlow_apply, meanChart_apply]; positivity, t.le, _, Ioo_subset_Icc_self $ spatialMask_q_range L _ hm,
    (coordinateQ_spec standardRegion.coord_pos standardRegion.coord_lt_one t).2, by
      have := nativePoint_inner n hT L ▸ Ioo_subset_Icc_self (nativeStrip_active hx).1
      simpa [normalizedCoordinates_eq, chartX, coordinateX, div_div] using this⟩, t⟩
theorem physicalScale_pos : 0 < physicalScale n x :=
  mul_pos (Q_pos n) $ standardRegion.chartQ_pos hx.1
theorem partitionFactor_eq_tail :
    partitionFactor B N0 n x =
      ∑ᶠ U : UnsignedLabel, mask (D h)
        (tailLabel (preparedFor B N0).N U) (physicalScale n x) (physicalPosition n x) ^ 2 := by
  have hT := nativeStrip_time hx
  have hQ := Q_pos n
  rw [finsum_eq_sum_of_support_subset (s := (unsignedLabels B N0 n).image relativeLabel), sum_image fun L _ M _ hLM ↦ label_injective nominal $ by simp_all [← relativeLabel_tail]]
  · simp [partitionFactor, relativeLabel_tail, nativePoint_mask n hT]
  intro U hU
  have hm := ne_zero_pow two_ne_zero hU
  obtain ⟨L, hL⟩ := physicalMask_has_index nominal
    (le_add_left $ Nat.one_le_of_lt ((preparedFor B N0).large _ le_rfl).four_le)
    le_add_self (physicalScale_pos n hx)
    (by have := nativeStrip_radius hx; positivity)
    (by positivity)
    (by
      have hq := coordinateQ_spec standardRegion.coord_pos standardRegion.coord_lt_one hT
      simpa [physicalScale, SimilarityProfile.D_eq, hq.2] using forwardScalar_scale hQ hq.1 (2 * h) x.slowPair.2)
    (by
      have := Ioo_subset_Icc_self (nativeStrip_active hx).1
      simp [physicalScale, mul_pow, sq_sqrt hQ.le, normalizedCoordinates_eq, chartX, coordinateX] at this ⊢
      field_simp at this ⊢
      assumption) hm
  exact mem_image.mpr ⟨L, (mem_product.1 $ activeLabels_cover n hx L 0 $ physicalMask_support_subset _ _ $ hL ▸ hm).1, tailLabel_injective _ $ (relativeLabel_tail ..).trans hL⟩
theorem spatialMask_zero_or_carrier :
    spatialMask L (nativePoint n x L) = 0 ∨ nativePoint n x L ∈ (preparedDomain B N0).carrier L :=
  (em _).imp_right $ spatialMask_carrier L (nativePoint_time n (nativeStrip_time hx) L)
theorem viewTangent_cross_zero
    {l m : Label B N0 × Fin 2} (hlm : l ≠ m) Y theta (i : Fin 2) :
    viewTangent n x l Y theta 0 * viewTangent n x m Y theta i.succ = 0 := by
  rcases spatialMask_zero_or_carrier n hx l.1 with hl | hpl <;>
    rcases spatialMask_zero_or_carrier n hx m.1 with hm | hpm <;>
    simp [viewTangent, physicalTangentMode_zero_of_mask, physicalTangentMode_eq_slot,
      nativePoint_scale, nativeStrip_time hx, *, amplitude,
      nativePoint_position, ← mul_assoc]
  exact mul_eq_zero.1 $ slots.wave_cross_zero l.1.val.property.1 m.1.val.property.1
    (hlm $ signedLabelOf_injective ·)
    (raw_support _ vectors_det _ 0) (raw_support _ vectors_det _ i.succ)
    (physicalScale_pos n hx) ..
theorem viewTangent_diagonal_average L
    (hL : L ∈ unsignedLabels B N0 n) j i :
    let p := nativePoint n x L
    doubleAverage (fun Y theta ↦
      viewTangent n x (L,j) Y theta 0 * viewTangent n x (L,j) Y theta i.succ) =
      (Q (cellBand L) ^ (-A h) *
        amplitude (epsilon h $ cellBand L) (spatialMask L p) (covariance B N0 L p)
          (actualTarget modulation p ·) j) ^ 2 * covariance B N0 L p i j := by
  rcases spatialMask_zero_or_carrier n hx L with hm | hp
  simp [viewTangent, physicalTangentMode_zero_of_mask, doubleAverage, angularMean, hm, amplitude]
  simp [viewTangent, physicalTangentMode_eq_slot, ← sourcePair_matrix hp, sourceMatrix_eq, hp,
    wave_common (nativeIndex h (label L).1) (active_cover_le n hL)]
  exact (Pulse.wave_covariance _ _ vectors_det _ _ (ci_pos _ j) slots.radius_pos _
    (slots.injective _) (raw_support _ vectors_det j) _ _ _ _ (modes_ne _ j) i).trans $ mul_assoc ..
theorem viewTangent_diagonal_continuous
    l (hl : l ∈ activeLabels standardRegion B N0 n) (i : Fin 2) :
    (∀ Y, Continuous fun theta ↦ viewTangent n x l Y theta 0 * viewTangent n x l Y theta i.succ) ∧
    Continuous (fun Y ↦ angularMean
      $ fun theta ↦ viewTangent n x l Y theta 0 * viewTangent n x l Y theta i.succ) := by
  rcases spatialMask_zero_or_carrier n hx l.1 with hm | hp <;>
    simp [viewTangent, physicalTangentMode_zero_of_mask, physicalTangentMode_eq_slot, continuous_const,
      angularMean_wave_product, modes_ne, *]
  have h m j k : Continuous (covered m ((sourcePair hp).pairData.raw vectors_det j k)) :=
    (periodize_continuous (((sourcePair hp).pairData.pulses j).profile_continuous _ k |>.comp $ by fun_prop) (raw_compact ..)).comp
      (cover.continuous.iterate m)
  exact ⟨fun _ ↦ by unfold wave; fun_prop, by fun_prop⟩
variable (B N0)
theorem tangentPiece_eq_view
    (l : Label B N0 × Fin 2) Y theta i :
    chartTangentVelocity l.2 l.1 n (waveFiber x Y theta) i =
      Q n ^ A h * viewTangent n x l Y theta i := by
  rw [piece_tangent_representation]
  unfold viewTangent physicalTangentMode tangentMode absoluteTangent absoluteAmplitude vectorMode mode absolutePhase carrier
  simp [← periodic_cutoff_amplitude l.2 l.1 _ $ nativePoint_profileRadius_mem n hx l.1]
  simp [nativePoint, nativeSlow_apply, meanChart_apply]
  left
  ring
end
section
variable (B N0)
theorem partitionFactor_eq_one n {x} (hx : x ∈ standardStrip.domain) (hq : physicalScale n x ≤ Q (preparedFor B N0).N) :
    partitionFactor B N0 n x = 1 :=
  partitionFactor_eq_tail n hx ▸ physical_mask_tail_sum_sq _ _ (physicalScale_pos n hx) hq _
theorem Q_antitone : Antitone Q :=
  fun m n hmn ↦ rpow_le_rpow_of_exponent_le one_le_two $ by simpa
theorem Q_succ n : Q (n + 1) = Q n / 2 := by
  simp [dyadicQ, neg_add_eq_sub, rpow_sub_one]
theorem physicalScale_tail {n} (hn : (preparedFor B N0).N + 1 ≤ n) {x} (hx : x ∈ standardStrip.domain) :
    physicalScale n x ≤ Q (preparedFor B N0).N :=
  (mul_le_mul_of_nonneg_left (show _ ≤ (2 : ℝ) from (standardRegion.q_mem _ hx.1).2) (Q_pos n).le).trans $ by linarith [Q_antitone hn, Q_succ (preparedFor B N0).N]
def tangentSum :=
  fun n z i ↦ ∑ l ∈ activeLabels standardRegion B N0 n,
    chartTangentVelocity l.2 l.1 n z i
def tangentCovariance i j
 :=
  bilinearCovariance (tangentSum B N0) (tangentSum B N0) i j
def leadingStress (i : Fin 2) n (x : MeanPoint) :=
  ![fst ℝ ℝ ℝ, snd ℝ ℝ ℝ] i (leadingVirtualStress certificate modulation n x)
def missingWeight :=
  ∑ m ∈ Finset.Ico (-1) (N : ℤ), dyadicMask m q ^ 2
theorem missingWeight_add_tail {q} (hq : 0 < q) (hq2 : q ≤ 2) :
    missingWeight N q + dyadicTail N q = 1 := by
  have hf : (support fun m ↦ dyadicMask m q ^ 2).Finite :=
    (dyadicMask_locallyFinite.point_finite ⟨q, hq⟩).subset fun _ ↦ by simp
  rw [← dyadicMask_sum_sq hq, ← finsum_mem_univ, ← Iio_union_Ici, finsum_mem_union' (Iio_disjoint_Ici le_rfl) (hf.subset inter_subset_right) $ hf.subset inter_subset_right, missingWeight, ← finsum_mem_coe_finset, ← show range (fun m : ℕ ↦ ((m + N : ℕ) : ℤ)) = Ici (N : ℤ) by
      ext k
      simp
      exact ⟨fun ⟨m, h⟩ ↦ by omega, fun h ↦ ⟨(k - N).toNat, by omega⟩⟩, finsum_mem_range fun _ _ ↦ by simp]
  congr 1
  apply finsum_mem_inter_support_eq'
  intro m hm
  have hs : q ∈ support (dyadicMask m) := by simpa using hm
  rw [dyadicMask_support] at hs
  have h4 : integerQ m < 2 ^ (2 : ℝ) := by norm_num; linarith [hs.1]
  rw [integerQ, rpow_lt_rpow_left_iff one_lt_two] at h4
  norm_cast at h4
  simp
  omega
theorem physicalScale_unweighted :
    UnweightedClass standardStrip 0 physicalScale := by
  simpa [coordinates, normalizedCoordinates_eq] using!
    band_smul ((coordinates_unweighted nominal standardRegion).clm $ .fst ℝ ℝ _) $ show BandBound standardStrip 0 Q from ⟨1, zero_le_one, 0, fun n ↦ by
        simpa [norm_of_nonneg (Q_pos n).le] using Q_le_one n⟩
theorem missingWeight_unweighted :
    UnweightedClass standardStrip 0
      $ fun n x ↦ missingWeight N $ physicalScale n x := by
  have hf := physicalScale_unweighted
  have := dyadicProfile_smooth
  have hs : Sm (missingWeight N) := .sum fun m _ ↦ by fun_prop [dyadicMask]
  norm_num [UnweightedClass, MemClass, StripData.Jets] at hf ⊢
  exact hf.comp
      (fun _ _ _ ↦ hs.contDiffAt)
      (by simp) $ JetContext.profile_prefix
        (JetBounds.compactSupport_bound hs (by
          unfold missingWeight
          rw [← Finset.sum_fn]
          exact .finset_sum fun m _ ↦ .comp_left (g := (· ^ 2)) (by simp [HasCompactSupport, dyadicMask_tsupport, isCompact_Icc]) (by norm_num))) physicalScale
theorem averagedDefect_meanClass i :
    MeanClass standardStrip 2 (meanBar (tangentCovariance B N0 0 i.succ) - leadingStress i) :=
  have key {n x} (hx : x ∈ standardStrip.domain) :
      meanBar (tangentCovariance B N0 0 i.succ) n x = partitionFactor B N0 n x * leadingStress i n x := by
    change doubleAverage (fun Y theta ↦ tangentSum B N0 n (waveFiber x Y theta) 0 *
      tangentSum B N0 n (waveFiber x Y theta) i.succ) = _
    have hT := nativeStrip_time hx
    have hQ := Q_pos n
    simp_rw [tangentSum, tangentPiece_eq_view B N0 n hx, ← mul_sum, mul_mul_mul_comm (Q n ^ A h) _ (Q n ^ A h), ← pow_two,
      doubleAverage_const_mul, sum_product_diagonal _ _ _ fun _ _ _ _ hne ↦ viewTangent_cross_zero n hx hne _ _ i]
    rw [doubleAverage_sum _ _ (viewTangent_diagonal_continuous n hx · · i |>.1)
      (viewTangent_diagonal_continuous n hx · · i |>.2), activeLabels_product, product_eq_sprod, sum_product,
      partitionFactor, sum_mul, mul_sum, show leadingStress i n x = (Q n ^ A h) ^ 2 * physicalScale n x ^ (-A h - 1 / 2) *
        stressVector modulation.profiles h (normalizedCoordinates h x.1).2 i by
      rw [leadingStress, physicalScale, ← rpow_mul_natCast hQ.le,
        mul_rpow hQ.le (coordinateQ_spec standardRegion.coord_pos standardRegion.coord_lt_one hT).1.le, ← mul_assoc, ← rpow_add hQ,
        leadingVirtualStress_eq certificate modulation n hT $ nativeStrip_radius hx]
      fin_cases i <;>
        simp [FinalSlowBase.leadingStress, stress, stressVector,
          normalizedCoordinates_eq, chartQ, epsilon, A] <;> ring_nf <;> simp]
    apply sum_congr rfl
    intro L hL
    simp_rw [viewTangent_diagonal_average n hx L hL]
    by_cases hm : spatialMask L (nativePoint n x L) = 0
    simp [hm, amplitude]
    have hc := sourcePair_strictCone L _ (spatialMask_carrier L (nativePoint_time n hT L) hm)
      (nativePoint_reference n hx L hm) $ nativePoint_weight_pos n hx L
    rw [← sourceMatrix_eq, sourcePair_matrix] at hc
    have hq := Q_pos $ cellBand L
    simp only [mul_pow, mul_assoc, ← mul_sum, weighted_columns_reconstruct _ _ (epsilon_pos h _).le hc]
    rw [← nativePoint_inner n hT L, actualTarget, epsilon, ← rpow_mul_natCast hq.le, ← mul_assoc (Q _ ^ _), ← rpow_add hq, ← nativePoint_scale n hT L, similarityScale, mul_rpow hq.le (coordinateQ_spec standardRegion.coord_pos standardRegion.coord_lt_one (nativePoint_time n hT L)).1.le]
    simp [A, normalizedCoordinates_eq, chartQ]
    ring_nf
  of_finite_bands (congr (by simpa using mul (neg $ missingWeight_unweighted (preparedFor B N0).N)
        $ (show MeanClass standardStrip 1 (leadingStress i) from
            (leadingVirtualStress_meanClass certificate modulation profile.fullTrueCone standardRegion).clm _)) fun n x hx ↦ by
          simp only [Pi.sub_apply, key hx, partitionFactor_eq_tail n hx,
            mask_tail_eq_dyadicTail _ _ $ physicalScale_pos n hx]
          linear_combination -leadingStress i n x * missingWeight_add_tail (preparedFor B N0).N (physicalScale_pos n hx)
            ((mul_le_of_le_one_left (standardRegion.chartQ_pos hx.1).le (Q_le_one n)).trans (standardRegion.q_mem _ hx.1).2))
    ((preparedFor B N0).N + 1)
    fun n hn x hx ↦ by
      simp only [Pi.sub_apply, key hx, partitionFactor_eq_one B N0 n hx $ physicalScale_tail B N0 hn hx]
      ring
theorem tangent_virtual_bar_meanClass :
    MeanClass standardStrip 2
      (meanBar (tangentCovariance B N0 0 1) -
        meanBar (commonContext B).virtualTheta) ∧
    MeanClass standardStrip 2
      (meanBar (tangentCovariance B N0 0 2) -
        meanBar (commonContext B).virtualAxial) := by
  have hs := virtualStress_sub_leading_meanClass certificate modulation upper B standardRegion
  refine ⟨congr (sub (averagedDefect_meanClass B N0 0) (hs.clm $ .fst ..)) ?_,
    congr (sub (averagedDefect_meanClass B N0 1) (hs.clm $ .snd ..)) ?_⟩ <;>
    exact fun _ _ _ ↦ (sub_sub_sub_cancel_right ..).trans $ congrArg _ (squareAverage_const _).symm
theorem liftedSupport_isClosed n c a b r :
    IsClosed $ liftedSupport n $ orientedRectangle c a b r := by
  have hq := quotientPoint_openQuotient.continuous
  convert (((show (fun z : ℝ × ℝ ↦ c + z.1 • a + z.2 • b) '' Icc (-r, -r) (r, r) = orientedRectangle c a b r by
    ext
    simp [orientedRectangle, abs_le, eq_comm, and_assoc, and_left_comm]) ▸ isCompact_Icc.image (by fun_prop)).image hq).isClosed.preimage
    (hq.comp (cover ^ n).continuous) using 1
  · rfl
  ext Y
  exact exists_congr fun x ↦ and_congr_right' (torusEq_iff_quotientPoint_eq.trans eq_comm)
variable (n : ℕ) (x : MeanPoint)
def absoluteAuxiliary :=
  (coverPower $ index h n).symm x.torusCoord
def physicalWindow :=
  (logCoordinate $ physicalScale n x, physicalPosition n x)
theorem physicalPosition_continuous : Continuous $ physicalPosition n := by
  fun_prop
theorem physicalWindow_continuousOn :
    ContinuousOn (physicalWindow n) standardStrip.domain :=
  (((physicalScale_unweighted.smooth n).continuousOn.log fun _ hx ↦ (physicalScale_pos n hx).ne').neg.div_const
    _).prodMk (physicalPosition_continuous n).continuousOn
end
section
variable (j : Fin 2) (L : Label B N0) (n : ℕ)
def cutAmplitude :=
  ((chartCoefficients j L).withCutoff $ chartCutoff j L).amplitude n
variable {x : MeanPoint} (hx : x ∈ standardStrip.domain) (theta : ℝ)
include hx
theorem cutAmplitude_eq_common :
    cutAmplitude j L n (x, theta) =
      (Q n ^ A h *
        Q (cellBand L) ^ (-A h)) •
      commonAmplitude j L (nativePoint n x L) (absoluteAuxiliary n x) := by
  rw [← periodic_cutoff_amplitude j L _ $
    nativePoint_profileRadius_mem n hx L, smul_comm, mul_smul]
  rfl
end
section
variable (l : Label B N0 × Fin 2)
theorem piece_support n x
    (hx : x ∈ standardStrip.domain) theta
    (ht : (x, theta) ∈ tsupport (((signedCoefficients l).withCutoff
      $ chartCutoff l.2 l.1).amplitude n)) :
    physicalWindow n x ∈ closedWindow (D h) (signedLabelOf l) ∧
      absoluteAuxiliary n x ∈ liftedSupport
        (nativeIndex h (signedLabelOf l).1)
        (slotSet h slots.radius radialVector temporalVector $ signedLabelOf l) :=
  by
    obtain ⟨hp, hs⟩ := closed_property_on_tsupport
      (standardStrip.isOpen_domain.preimage continuous_fst) hx
      ((((physicalScale_unweighted.smoothAt n x ⟨hx, trivial⟩).continuousAt.prodMk
        (physicalPosition_continuous n).continuousAt).prodMk
        ((coverPower _).symm.continuous.comp continuous_snd).continuousAt).comp continuous_fst.continuousAt)
      ((labelRegion_closed _ $ signedLabelOf l).prod $ liftedSupport_isClosed ..)
      (fun y hy hn ↦ by
        have hT := nativeStrip_time hy
        have hc := right_ne_zero_of_smul $ (cutAmplitude_eq_common _ _ n hy _).symm.trans_ne hn
        have hm := mt (commonAmplitude_zero_of_mask _ _ _ · _) hc
        constructor
        · exact physicalMask_support_subset _ _ (nativePoint_mask n hT _ ▸ hm :)
        · rw [commonAmplitude_eq_source _ _ $ spatialMask_carrier _ (nativePoint_time n hT _) hm, actualAmplitude_eq] at hc
          refine (ne_iff.1 hc).elim fun k ↦ ?_
          simp [slotAmplitude]
          solve_by_elim [covered_support, raw_support]) ht
    exact ⟨⟨Icc_subset_Icc (by linarith) (by linarith) $ (labelRegion_band hp).elim $ logCoordinate_in_band (physicalScale_pos n hx),
      physicalSlowMask_tsupport_subset_physicalBox _ l.1.val.property.1 _ _ hp.2⟩, hs⟩
variable (n : ℕ) {x : MeanPoint} (hs : x.slowPair ∈ standardRegion.carrier) (theta : ℝ) (hl : l ∉ activeLabels standardRegion B N0 n)
include hs hl
theorem nativeCoefficients_inactive :
    (signedCoefficients l).amplitude n (x, theta) = 0 ∧
      (signedCoefficients l).pressure n (x, theta) = 0 := by
  have ha Y : attachedRawVelocity l.2 l.1 (nativePoint n x l.1, Y) = 0 ∧ attachedRawPressure l.2 l.1 (nativePoint n x l.1, Y) = 0 := by
    unfold attachedRawVelocity attachedRawPressure nativeExtension extension
    split_ifs with hr
    · by_contra hn
      have hT := standardRegion.time_pos _ hs
      exact hl $ activeLabels_cover n ((nativeStrip_mem ..).mpr ⟨hs, nativePoint_profileRadius n hT _ ▸ hr⟩) _ _ $
        physicalMask_support_subset _ _ $ (nativePoint_mask n hT _).symm.trans_ne fun hz ↦ hn $ by
          simp [outerRawVelocity, outerRawPressure, rawVelocity, hz, amplitude, rawPressure_zero_of_velocity_zero]
    simp
  simp_all [chartCoefficients, absoluteAmplitude, absolutePressure, uncutAmplitude, uncutPressure, nativePoint]
theorem piece_velocity_inactive :
    chartVelocity standardRegion l.2 l.1 n (x, theta) = 0 :=
  image_eq_zero_of_notMem_tsupport $ notMem_subset (chartVelocity_tsupport ..) $ notMem_tsupport_iff_eventuallyEq.mpr $ by
    filter_upwards [(standardRegion.isOpen.preimage continuous_fst.fst.snd).mem_nhds hs] with y hy
    exact smul_eq_zero_of_right _ (nativeCoefficients_inactive l n hy y.2 hl).1
theorem piece_pressure_inactive :
    chartPressure l.2 l.1 n (x, theta) = 0 := by
  unfold chartPressure mode WaveCoefficients.withCutoff
  simp [nativeCoefficients_inactive l n hs theta hl]
theorem piece_excluded_inactive :
    chartExcluded l.2 l.1 n (x, theta) = 0 := by
  funext i
  simp [chartExcluded, vectorMode, mode, excludedSlotError, (nativeCoefficients_inactive l n hs theta hl).1]
end
end ActualPrimaryCovariance
end NavierStokes

namespace NavierStokes
open BaseChartJets
open CorrectionInitialization.ActualPrimary (preparedFor preparedDomain signedCoefficients)
open Filter Function Set Real ContinuousLinearMap CoordinateAlgebra HarmonicWaveInteraction PhysicalParticularWave PrimaryTargetBounds
-- === NavierStokes.ActualPhaseDefect ===
open PhaseJetBounds PrimaryGeometryAssembly
namespace ActualPhaseDefect
open HarmonicCalculus BaseContextAssembly FinalSlowBase LinearWaveResidual LocalSignedRequest NominalConeAssembly PhaseCalculus PhaseJetBounds.PolynomialJets TorusInverse SlowBorelBase
open ActualSignedGeometry (dyadic_ratioPower_le normalScale normalScale_value powerBound powerBound_one clockWindow slowChange_time)
open BaseRadialJets
open ChartScales (Q Q_le_one Q_pos epsilon_pos epsilon carrier)

open SlotColoring (Label)
open HarmonicResidual (angularDirection)
open PrimaryMaterialDefect
open ChartScales (Q)
variable {p : SlowPoint}
section
variable {out : OutgoingProfile.Profile} {W : NominalProfile.Witness out} (H : Certificate W) {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld) (upper : ℝ) (B n m : ℕ)
theorem radialSlow_change p :
    radialSlow H v upper B n p =
      velocityWeight out.h (Q n) (Q m) *
        radialSlow H v upper B m
          (parameterChange out.h (Q n) (Q m) p) := by
  unfold radialSlow BaseRadialJets.radial
  rw [bandPoint_change (Q_pos m),
    velocityWeight, ← mul_assoc,
    ratioPower_rescale $ Q_pos m]
section
variable (hT : 0 < p.2.1)
include hT
theorem axialSlow_change :
    axialSlow H v upper B n p =
      velocityWeight out.h (Q n) (Q m) *
        axialSlow H v upper B m
          (parameterChange out.h (Q n) (Q m) p) := by
  unfold axialSlow
  let e1 := Q_pos n
  rw [axial_eq_normalized_velocity (scales_strictMono H v upper B)
      out.h_pos out.h_lt_half e1 (coefficients_smooth H v) hT
     ,
    axial_eq_normalized_velocity (scales_strictMono H v upper B)
      out.h_pos out.h_lt_half (Q_pos m) (coefficients_smooth H v) (slowChange_time e1 (Q_pos m) hT)
      (C := W.norm),
    bandPoint_change (Q_pos m),
    velocityWeight, ← mul_assoc,
    ratioPower_rescale $ Q_pos m]
theorem frequencySlow_change (hR : 0 < p.1) :
    frequencySlow H v upper B n p =
      clockWeight out.h (Q n) (Q m) *
        frequencySlow H v upper B m
          (parameterChange out.h (Q n) (Q m) p) := by
  have hn := Q_pos n
  have hm := Q_pos m
  have hs := scales_strictMono H v upper B
  have hd := coefficients_smooth H v
  unfold frequencySlow
  rw [frequency_eq_normalized_velocity hs
      out.h_pos out.h_lt_half hn hd hT hR,
    frequency_eq_normalized_velocity hs
      out.h_pos out.h_lt_half hm hd (slowChange_time hn hm hT) $ mul_pos (ratioPower_pos hn hm _) hR,
    bandPoint_change hm,
    parameterChange_apply,
    clock_eq_velocity_radial hn hm, velocityWeight, ← ratioPower_rescale hm]
  field_simp [ne_of_gt (ratioPower_pos hn hm _)]
end
end
section
open CorrectionInitialization.ActualPrimary
variable {B N0}
section
variable (j : Fin 2)
section
variable (L : Label B N0)
section
include L
def defect n :=
  (chartCoefficients j L).defect
    (productStrip $ nativeStrip nominal standardRegion)
    (commonDirections B) n
abbrev phaseExpr {ι} (P : PhaseFamily ι) ε
    (r : SlowPoint → ℝ) i (z : SlowPoint × ℝ) :=
  expression ε (P.p i) (P.pz i) (P.x0 i) z.2 (r z.1) (P.G i z.1)
    (slowR (P.F i) z.1) (slowR (P.G i) z.1)
    (slowT (P.F i) z.1) (slowT (P.G i) z.1)
    (slowZ (P.F i) z.1) (slowZ (P.G i) z.1)
def nativeReduced (i : Label B N0 × Fin 2) z :=
  phaseExpr (phases B N0 i.2).phase 1 (reducedRadial (scales certificate modulation upper B) h
    (coefficients certificate modulation) $ Q $ cellBand i.1) i.1 z

def nativeExpression n k (x : WavePoint) :=
  phaseExpr (phases B N0 j).phase (epsilon h $ cellBand L)
    (radialSlow certificate modulation upper B $ cellBand L) L (clockReadout $ chartCopyPoint j L n k x.1)

abbrev reducedExpression n k (x : WavePoint) :=
  nativeReduced (L, j) (clockReadout $ chartCopyPoint j L n k x.1)
end
def materialWeight n :=
  ((carrier h $ cellBand L:ℝ)/(carrier h n:ℝ)) *
    clockWeight h (Q n) (Q $ cellBand L) *
    (epsilon h (cellBand L)/epsilon h n)
open ActualPrimaryCoherence.CopyChart (waveCopyPoint native_base_differentiable nativePhase_radial
  phase_fderiv waveCopyLinear waveCopyLinear_time waveCopyLinear_axial waveCopyLinear_angular
  radialScale copyPoint_time_pos) in
set_option maxHeartbeats 1200000 in
/-- Differentiate the phase in the same affine copy chart used by its normal. -/
theorem chart_defect_reduced_germ n k {x : WavePoint}
    (hT : 0 < x.1.slowPair.1) (hR : 0 < x.1.1.1)
    (hc : (chartCopyPoint j L n k x.1).2 ∈ (clockWindow slots $ cellBand L).core) :
    defect j L n =ᶠ[𝓝 x]
      fun y ↦ epsilon h n * materialWeight L n * reducedExpression j L n k y := by
  let m := cellBand L
  let c := (carrier h m : ℝ) / (carrier h n : ℝ)
  let v := velocityWeight h (Q n) (Q m)
  let t := clockWeight h (Q n) (Q m)
  let e := epsilon h m
  filter_upwards [(chart_copy_phase_germ j L n k hc).fderiv (𝕜 := ℝ),
    continuousAt_const.eventually_lt continuousAt_fst.fst.snd.fst hT,
    continuousAt_const.eventually_lt continuousAt_fst.fst.fst hR] with y hy hTy hRy
  let z := waveCopyPoint j L n k y
  have hs : z.1.1 = parameterChange h (Q n) (Q m) y.1.1 :=
    nativeSlow_toAbsolute_eq_slowChange L n y.1
  obtain ⟨hF,hG⟩ := native_base_differentiable j L n k hRy hTy
  have hD := phase_fderiv j L n (k := k) hy hF hG
  have hb : (chartCoefficients j L).radialBase n y = v * radialSlow certificate modulation upper B m z.1.1 := by
    rw [hs]
    exact radialSlow_change certificate modulation upper B n m y.1.1
  have hf : (chartCoefficients j L).frequencyBase n y = t * (phases B N0 j).phase.F L z.1.1 := by
    rw [hs]
    exact frequencySlow_change certificate modulation upper B n m hTy hRy
  have hg : (chartCoefficients j L).axialBase n y = v * (phases B N0 j).phase.G L z.1.1 := by
    rw [hs]
    exact axialSlow_change certificate modulation upper B n m hTy
  have hv : t = v * radialScale L n :=
    clock_eq_velocity_radial (Q_pos n) (Q_pos m) h
  calc
    _ = (c * t) * nativeExpression j L n k y := by
      rw [show nativeExpression j L n k y = _ from
        (materialPhaseDefect_slot_formula e ((phases B N0 j).phase.p L) _ _
          (radialSlow certificate modulation upper B m) _ _ z (epsilon_pos h m).ne' hF hG).symm]
      simp only [defect, LinearWaveBounds.WaveCoefficients.defect, materialPhaseDefect, along, rDeriv,
        hD, waveCopyLinear_time, nativePhase_radial j L n y (z := waveCopyPoint j L n k y) hF hG, waveCopyLinear_axial, waveCopyLinear_angular, hb, hf, hg, map_smul, smul_eq_mul]
      simp only [timeDirection, nativePhase, e, m, t, v, z] at hv ⊢
      rw [hv]
      ring
    _ = _ := by
      rw [show nativeExpression j L n k y = e * reducedExpression j L n k y by
        dsimp [nativeExpression, reducedExpression, nativeReduced, phaseExpr, radialSlow, expression, e, epsilon, m]
        rw [radial_eq (scales_strictMono ..)
          outgoing.h_pos outgoing.h_lt_half (Q_pos m) (coefficients_smooth certificate modulation)
          (show 0 < (chartCopyPoint ..).1.2.1 from copyPoint_time_pos j L n k hTy)]
        ring]
      dsimp [materialWeight, c, t, e, m]
      field_simp [(epsilon_pos h n).ne']
end
def materialWeightBound :=
  2*powerBound (h/2+1/2) *
    powerBound (A h-h)
open CorrectionInitialization.CommonWindow Scaling in
theorem active_materialWeight_bound (L : Label B N0) n (hactive : cellBand L ∈ levels n) :
    0 < materialWeight L n ∧ materialWeight L n ≤ materialWeightBound :=
  ⟨mul_pos
        (mul_pos (div_pos (carrier_frequency_pos $ epsilon_pos h _)
          $ carrier_frequency_pos $ epsilon_pos h _)
          $ ratioPower_pos (Q_pos n) (Q_pos _) _)
        $ div_pos (epsilon_pos h _) $ epsilon_pos h _, (show materialWeight L n =
      normalWeight (Q n) (Q $ cellBand L)
        (carrier h n) (carrier h $ cellBand L) *
      ratioPower (Q n) (Q $ cellBand L)
        (A h-h) by
          unfold materialWeight normalWeight clockWeight
          rw [show epsilon h (cellBand L)/epsilon h n = ratioPower (Q n) (Q $ cellBand L) (-h) by
              simp [epsilon, ratioPower, rpow_neg (Q_pos _).le, inv_mul_eq_div]]
          simp only [mul_assoc, ratioPower_mul
            (Q_pos n) $ Q_pos $ cellBand L]
          congr 2
          unfold A
          ring) ▸ mul_le_mul (by
          have hb := ((normalScale (fun _ _ ↦ distance) outgoing.h_nonneg).bounds L n hactive).2
          rw [normalScale_value] at hb
          exact hb) (dyadic_ratioPower_le (distance hactive).1 (distance hactive).2 _)
        (ratioPower_pos (Q_pos n) (Q_pos _) _).le
        $ by linarith [powerBound_one $ h/2+1/2]⟩
def paddedRegion : SlowRegion (2 * h) :=
  SlowRegion.of_window (qlo := 1 / 4) (qhi := 4)
    (by linarith [outgoing.h_pos]) (by linarith [outgoing.h_lt_half]) (by norm_num)
abbrev phaseSlowDomain : Domain (Label B N0 × Fin 2) SlowPoint :=
  selectedDomain Prod.fst
open Prod in
def phaseData : PrimaryPulseBounds.PhaseConstruction $ phaseSlowDomain (B := B) (N0 := N0) :=
  constructSelected (preparedFor B N0) slots.radius_pos fst snd
def phaseSlotDomain (D : Domain (Label B N0 × Fin 2) SlowPoint) :=
  D.slot phaseData.openV
section
variable (U : SlowRegion $ 2*h)
def reducedSlowDomain : Domain (Label B N0 × Fin 2) SlowPoint :=
  { phaseSlowDomain with
    carrier i := phaseSlowDomain.carrier i ∩ slowCarrier nominal U
    isOpen i := (phaseSlowDomain.isOpen i).inter $ slowCarrier_open nominal U
    scale_le_growth i x hx := phaseSlowDomain.scale_le_growth i x hx.1 }
def reducedJetDomain :
    Domain (Label B N0 × Fin 2) $ SlowPoint × ℝ :=
  phaseSlotDomain (reducedSlowDomain U)
end
abbrev phaseSize B N0 := (phaseData (B := B) (N0 := N0)).M
theorem one_le_phaseSize : 1 ≤ phaseSize B N0 := phaseData.one_le_M
section
variable {D : Domain (Label B N0 × Fin 2) SlowPoint} (hs : ∀ l, D.scale l = phaseSlowDomain.scale l)
include hs
theorem phase_base_polynomial 
    (hc : ∀ l, D.carrier l ⊆ phaseSlowDomain.carrier l) :
    PolynomialJets D phaseData.phase.F ∧ PolynomialJets D phaseData.phase.G :=
  ⟨phaseData.baseF.restrict_reindex id (fun l ↦ (hs l).ge) hc,
   phaseData.baseG.restrict_reindex id (fun l ↦ (hs l).ge) hc⟩
theorem phase_slot_polynomial
    :
    PolynomialJets (phaseSlotDomain D) (fun _ z ↦ z.2) :=
  PolynomialJets.slot_snd (m := 1) one_le_phaseSize $ by simpa [hs] using phaseData.slot
end
theorem phase_const_polynomial {D : Domain (Label B N0 × Fin 2) $ SlowPoint × ℝ}
    {f : Label B N0 × Fin 2 → ℝ} (hf : ∀ l, |f l| ≤ phaseSize B N0) :
    PolynomialJets D (fun l _ ↦ f l) :=
  WeightedJets.const_uniform _ $ by simpa using hf
theorem native_phase_jets U :
    let a := (phaseData (B := B) (N0 := N0)).phase
    PolynomialJets (reducedJetDomain U) a.normal ∧
    PolynomialJets (reducedJetDomain U) a.velocity ∧
    PolynomialJets (reducedJetDomain U) a.shear := by
  obtain ⟨hF,hG⟩ := phase_base_polynomial (D := reducedSlowDomain U)
    (fun _ ↦ rfl) fun _ ↦ inter_subset_left
  exact phaseData.phase.polynomial_jets (reducedSlowDomain U) phaseData.openV hF hG
    phaseData.r_pos one_le_phaseSize phaseData.constants
    (fun l p hp ↦ phaseData.radius l p hp.1) phaseData.slot
end
theorem native_reduced_polynomial U :
    PolynomialJets (reducedJetDomain (B := B) (N0 := N0) U) nativeReduced := by
  let D := reducedSlowDomain (B := B) (N0 := N0) U
  obtain ⟨hF,hG⟩ := phase_base_polynomial (D := D) (fun _ ↦ rfl) fun _ ↦ inter_subset_left
  have slot {f : _ → _ → ℝ} (hf : PolynomialJets D f) := hf.lift_slot phaseData.openV
  have hbb := slot $ (AllBandBaseJets.reducedRadial_jets (U := D.carrier)
      outgoing.h_pos outgoing.h_lt_half (geometryRadius_pos nominal U)
      (half_pos U.qlo_pos)
      (geometryUpper_pos U) (activeLeft_pos nominal) (native_geometry_on nominal U fun _ ↦ inter_subset_right)
      (coefficients_smooth certificate modulation)
      (scales_admissible_on certificate modulation upper B
        (activeLeft_pos nominal).le le_sup_right)
      (Q $ cellBand ·.1)
      (fun _ ↦ Q_pos _) fun _ ↦ Q_le_one _).polynomial
  choose _ hp hpz hx0 using (phaseData (B := B) (N0 := N0)).constants
  change PolynomialJets (phaseSlotDomain D) fun i z ↦
    phaseExpr phaseData.phase 1 _ i z
  have mix w :=
    ((phase_const_polynomial hp).mul_unit $ slot $ hF.directional w).add $ (phase_const_polynomial hpz).mul_unit $ slot $ hG.directional w
  simpa [expression, slowR, slowT, slowZ, phaseSlotDomain] using
    (hbb.mul_unit $ phase_const_polynomial hx0).sub $ (phase_slot_polynomial (D := D) fun _ ↦ rfl).mul_unit $
      ((hbb.mul_unit $ mix (1, 0, 0)).sub $ mix (0, 1, 0)).add $
        (slot hG).mul_unit $ mix (0, 0, 1)
end
end ActualPhaseDefect
-- === NavierStokes.ActualPrimaryBounds ===
open PhysicalGraphBounds
abbrev SignedLabel B N0 := CorrectionInitialization.ActualPrimary.Label B N0 × Fin 2
namespace ActualPrimaryBounds
open WeightedClasses PrimaryCopyBounds CorrectionInitialization ActualPhaseDefect ActualPrimary BaseContextAssembly ChartScales CommonWindow CurlClassBounds LabelSumBounds LinearWaveBounds LinearWaveBounds.WaveCoefficients LocalizedWaveBounds NativeBandExtension PeriodizedWaveBounds PhaseCalculus PrimaryPulseBounds SimilarityHomogeneity TorusInverse WaveEdgeExtension WaveEnvelopeTransport CommonCoverClass TorusAverages ActualPrimaryCovariance ActualPrimaryCoherence PhaseConstruction SignedWaveUpdate WeightedJets GaussianTailFlat
open ActualSignedGeometry hiding radialVector temporalVector vectors_det

variable {E : Type*}
abbrev region := standardRegion
abbrev strip := standardStrip
abbrev CopyIndex B N0 := SignedLabel B N0 × Frequency
variable {B N0 : ℕ}
section
variable (l : SignedLabel B N0)
def spatialLabel :=
  PartitionedCovariance.signedLabel (label l.1) l.2
theorem label_large : 4 ≤ (spatialLabel l).1 :=
  ((preparedFor B N0).large _ l.1.property).four_le
def near n :=
  1 ≤ n ∧ cellBand l.1 ∈ levels n
section
variable {l : SignedLabel B N0}
theorem near_distance {n} (hn : near l n) :
    n ≤ (spatialLabel l).1 + 4 ∧ (spatialLabel l).1 ≤ n + 4 :=
  distance hn.2
theorem near_growth_le {n} (hn : near l n) :
    bandGrowth (cellBand l.1) ≤ 25 * bandGrowth n :=
  bandGrowth_eq hn.1 ▸ max_le (by linarith [S_ge_one hn.1]) (S_window_le hn.1 (near_distance hn).2)
end
variable (n)
/-- The copy sum and signed stages use the same chart through absolute coordinates. -/
abbrev copyPoint k := chartCopyPoint l.2 l.1 n k
abbrev copyLinear := chartCopyLinear l.2 l.1 n
def copyCost :=
  slowChangeCost h +
    25 * bandArgumentCost
      (slotChart vectors_det)
      (gap h + SlotColoring.nativeGap h)
theorem copyCost_one : 1 ≤ copyCost := by
  unfold copyCost
  linarith [slowChangeCost_one h, bandArgumentCost_one_le (slotChart vectors_det) $ gap h + SlotColoring.nativeGap h]
def copyCells : Cells MeanPoint Frequency :=
  (ActualPrimary.copyCells l.2 l.1).preimages (fun n ↦ (toAbsolute n).continuous)
def pulseEnvelope :=
  referenceP ((signedPhase l).lam l.1)
    ((signedPhase l).u l.1) $ (signedPhase l).L l.1
section
variable (x : MeanPoint)
def envelope :=
  copyEnvelope (chartGeometry n l.2 l.1) slots.radius
    ((signedPhase l).L l.1) (pulseEnvelope l) x.torusCoord
theorem envelope_nonneg : 0 ≤ envelope l n x := copyEnvelope_nonneg _ _ _ (le_of_lt $ referenceP_pos _ _ _ ·) _
end
theorem envelope_separated :
    Separated (chartGeometry n l.2 l.1) slots.radius ((signedPhase l).L l.1) :=
  (clockWindow_injective _ _).mono $ image_mono (clockWindow l.1).core_subset_outer
theorem envelope_copy {k x} (hn : near l n) (hx : x ∈ (copyCells l).carrier n k) :
    envelope l n x = pulseEnvelope l (copyPoint l n k x).2.2 :=
  have he : (copyPoint l n k x).2 = (chartGeometry n l.2 l.1).coordinates k x.torusCoord :=
    chartGeometry_coordinates n l.2 l.1 (index_le hn.2) ..
  he ▸ copyEnvelope_eq_copy (envelope_separated l n) _ (he ▸ hx)
section
variable (k) {x : MeanPoint} (hx : x ∈ strip.domain)
include hx
theorem copyPoint_radial :
    copyPoint l n k x ∈ radialInterior nominal := by
  refine ⟨nativePoint_time n (nativeStrip_time hx) _, ?_⟩
  change profileRadius h (copyPoint l n k x).1 ∈ Ioo _ _
  erw [nativePoint_profileRadius n (nativeStrip_time hx)]
  exact ((nativeStrip_mem nominal region x).mp hx).2

theorem copyPoint_weight :
    movingWeight nominal (copyPoint l n k x).1 = strip.zeta x := by
  unfold movingWeight
  erw [nativeStrip_zeta nominal region x, nativePoint_profileRadius n (nativeStrip_time hx)]
  rfl
end
end
theorem copyPoint_growth {l} {n} (hn : near l n)
    k {x} (hx : x ∈ strip.domain) :
    (radialDomain
      (preparedFor B N0)).growth l.1 (copyPoint l n k x) ≤
        25 * strip.growth n x := by
  erw [radialDomain_growth, edgeGrowth, logCoordinate, nativeRadius, nativePoint_profileRadius n (nativeStrip_time hx), profileRadius_ratio]
  exact (mul_le_mul_of_nonneg_right (near_growth_le hn) (by positivity)).trans_eq (mul_assoc ..)
theorem epsilon_power_window {n m} (hnm : n ≤ m + 4) (hmn : m ≤ n + 4) α :
    epsilon h m ^ α ≤
      powerBound (-(h * α)) *
        epsilon h n ^ α := by
  rw [← div_le_iff₀ $ rpow_pos_of_pos (epsilon_pos _ _) α]
  simpa [epsilon, ← rpow_mul (Q_pos _).le, ratioPower, rpow_neg (Q_pos _).le, inv_mul_eq_div] using
    dyadic_ratioPower_le hnm hmn $ -(h * α)
/-- The envelope of the native band extension is the pulse envelope in the clock variable. -/
theorem nativeEnvelope_eq (l : SignedLabel B N0) x :
    NativeBandExtension.envelope (preparedFor B N0) slots.radius_pos l.2 l.1 x =
      pulseEnvelope l x.2.2 :=
  mul_div_cancel₀ x.2.2 ((phases B N0 0).L_pos l.1).ne' ▸ rfl
abbrev nativeWeight (α : ℝ) (l : SignedLabel B N0) :=
  bandWeight (preparedFor B N0) slots.radius_pos l.2 α l.1
def coefficientScale a (l : SignedLabel B N0) n :=
  ratioPower (Q n) (Q $ cellBand l.1) a
section
variable {X D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

abbrev copyReadout (L : LinR X MeanPoint) (R : SignedLabel B N0 → LinR MeanPoint D)
    (i : ℕ × CopyIndex B N0) (x : X) :=
  R i.2.1 (copyPoint i.2.1 i.1 i.2.2 (L x))

theorem copyReadout_bound {L : LinR X MeanPoint} (hL : ‖L‖ ≤ 1)
    {R : LinR MeanPoint D} {l : SignedLabel B N0} {n M G}
    (hR : ‖R‖ ≤ M) (hn : near l n) (hG : strip.slow n ≤ G) :
    ‖R.comp ((copyLinear l n).comp L)‖ ≤ M * copyCost * G := by
  let P := nativeParameter l.1 n
  let g := chartGeometry n l.2 l.1
  rw [mul_assoc, show copyLinear l n = P.prodMap g.coordinateLinear by
    have he x := chart_nativePoint l.2 l.1 n (index_le hn.2) 0 x
    refine ContinuousLinearMap.ext fun y ↦ add_right_cancel (b := chartCopyPoint l.2 l.1 n 0 0) ?_
    rw [← chartCopyPoint_affine, he y, he 0]
    change (P y.1, g.coordinates 0 y.2) =
      (P y.1, g.coordinateLinear y.2) + (P 0, g.coordinates 0 0)
    rw [map_zero, g.coordinates_eq_affine]
    exact Prod.ext (add_zero _).symm (add_comm ..)]
  exact norm_comp_bounds hR $ norm_comp_contract_right ((norm_copyLinear_le slots vectors_det outgoing.h_nonneg
    (indexBounds h outgoing.h_nonneg) (n := n) (l := spatialLabel l) hn.1 (label_large l) (near_distance hn).1
    (near_distance hn).2).trans $ mul_le_mul_of_nonneg_left hG (zero_le_one.trans copyCost_one)) hL

/-- Pull jets through the same affine copy chart on a mean point, or through
its composition with a contracting projection. -/
theorem copyReadout_jets {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {V : JetContext ι D} {w loss} {f : ι → D → F}
    (hf : WeightedJets V w loss f) (a : ℕ × CopyIndex B N0 → ι)
    {L : LinR X MeanPoint} (hL : ‖L‖ ≤ 1)
    {R : SignedLabel B N0 → LinR MeanPoint D} {C : JetContext (ℕ × CopyIndex B N0) X}
    {W M r} (hR : ∀ l, ‖R l‖ ≤ M)
    (hm : ∀ i x, x ∈ C.carrier i → near i.2.1 i.1 ∧
      strip.slow i.1 ≤ C.growth i x ∧ copyReadout L R i x ∈ V.carrier (a i))
    (hg : ∀ i x, x ∈ C.carrier i → V.growth (a i) (copyReadout L R i x) ≤ 25 * C.growth i x)
    (hw : ∀ m i x, x ∈ C.carrier i →
      V.scale (a i) ^ (-loss m) * w (a i) (copyReadout L R i x) ≤
        C.scale i ^ (-r m) * W i x) :
    WeightedJets C W r (fun i x ↦ f (a i) (copyReadout L R i x)) :=
  hf.precomp_affine (p := 1) (q := 1) a (fun i ↦ (R i.2.1).comp ((copyLinear i.2.1 i.1).comp L))
    (fun i x ↦ by
      simpa only [copyReadout, map_zero, ContinuousLinearMap.comp_apply] using
        (congrArg (R i.2.1) (chartCopyPoint_affine i.2.1.2 i.2.1.1 i.1 i.2.2 (L x))).trans (map_add ..))
    (fun i x hx ↦ (hm i x hx).2.2) (one_le_mul_of_one_le_of_one_le (le_max_left 1 M) copyCost_one) Nat.one_le_ofNat
    (fun i x hx ↦ by
      obtain ⟨hn, hG, -⟩ := hm i x hx
      simpa using copyReadout_bound hL ((hR _).trans (le_max_right 1 M)) hn hG)
    (by simpa using hg) hw

end

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
def copied
    a (f : SignedLabel B N0 → MeanPoint → E) l n
    k x := by
  classical
  exact if near l n then coefficientScale a l n • f l (copyPoint l n k x) else 0
theorem copied_support a {f : SignedLabel B N0 → MeanPoint → E}
    (hf : ∀ l x, f l x ≠ 0 → x.2 ∈ (clockWindow l.1).core) l n k :
    support (copied a f l n k) ⊆ (copyCells l).carrier n k :=
  fun x hx ↦ hf l (copyPoint l n k x) fun hz ↦ hx $ by simp [copied, hz]
abbrev copyPatch (l : SignedLabel B N0) n k :=
  (copyCells l).carrier n k ∩ {x : MeanPoint | near l n}

theorem copyPatch_or_zero a (f : SignedLabel B N0 → MeanPoint → E) l n k x
    (hx : x ∈ (copyCells l).carrier n k) :
    x ∈ copyPatch l n k ∨ GermEq x (copied a f l n k) 0 :=
  (em _).imp (⟨hx, ·⟩) fun h ↦ .of_forall fun _ ↦ if_neg h

theorem copied_uniformLocalJets
    {a α} {f : SignedLabel B N0 → MeanPoint → E}
    (hf : (signDomain $ radialDomain
      (preparedFor B N0)).Jets (nativeWeight α) f) :
    UniformLocalJets strip
      (fun l n ↦ strip.waveWeight (envelope l n)) α
      copyPatch $ copied a f := by
  refine ((copyReadout_jets ((hf.reindex fun i : ℕ × CopyIndex B N0 ↦ i.2.1).index_smul
      fun i ↦ coefficientScale a i.2.1 i.1) id norm_id_le
      (fun _ ↦ norm_id_le)
      (fun i x hx ↦ ⟨hx.2.2, strip.slow_le_growth i.1 x, copyPoint_radial _ i.1 _ hx.1, trivial⟩)
      (fun i x hx ↦ copyPoint_growth hx.2.2 _ hx.1) ?_ : UniformLocalJets strip
        (fun l n x ↦ powerBound a * powerBound (-(h * α)) * strip.waveWeight (envelope l n) x) α copyPatch
        fun l n k x ↦ coefficientScale a l n • f l (copyPoint l n k x)).reweight_factor
      (fun _ _ _ ↦ mul_nonneg (sqrt_nonneg _) $ envelope_nonneg ..) (B := powerBound a * powerBound (-(h * α)))
      (by unfold powerBound; positivity) (h := fun _ _ _ _ _ ↦ le_of_eq (by ring))).congr_germ fun i _ hx ↦
    .of_forall fun _ ↦ (if_pos hx.2.2).symm
  -- remaining goal: the native weight at the copy point against the scaled wave weight
  rintro m ⟨n,l,k⟩ x ⟨hx,hk⟩
  obtain ⟨hn, hl⟩ := near_distance hk.2
  simp [JetContext.reindex, copyReadout, coefficientScale, abs_of_pos (ratioPower_pos (Q_pos _) (Q_pos _) _), nativeWeight, bandWeight, nativeEnvelope_eq,
    copyPoint_weight l n k hx, ← envelope_copy _ _ hk.2 hk.1]
  change coefficientScale a l n * _ ≤ epsilon h n ^ α * _
  simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_right (mul_le_mul (dyadic_ratioPower_le hn hl a) (epsilon_power_window hn hl α) (rpow_nonneg (epsilon_pos _ _).le _) $ zero_le_one.trans $ powerBound_one _ : coefficientScale a l n * epsilon h (cellBand _) ^ α ≤ _) $ mul_nonneg (sqrt_nonneg (strip.zeta x)) (envelope_nonneg l n x)
theorem complex_velocity_native_jets :
    (signDomain $ radialDomain
      (preparedFor B N0)).Jets (nativeWeight $ 1 / 2)
      $ fun l x ↦ complexify $ attachedRawVelocity l.2 l.1 x :=
  (stack_finite fun j ↦ (attachedRawVelocity_regular B N0 j).1).clm complexify
def periodized
    a (f : SignedLabel B N0 → MeanPoint → E) l n :=
  copySum $ copied a f l n
/-- A rescaled point in two dyadic bands puts their indices within two steps. -/
theorem near_of_band (l : SignedLabel B N0) n {p}
    (ht : 0 < p.2.1) (hp : chartQ h p ∈ Icc (1 / 2 : ℝ) 2)
    (hq : chartQ h (nativeParameter l.1 n p) ∈ Icc (1 / 2 : ℝ) 2) :
    near l n := by
  have hb k (hk : Q n * chartQ h p / Q k ∈ Icc (1 / 2 : ℝ) 2) :=
    PhysicalWaveSum.logCoordinate_in_band
      ((div_pos_iff_of_pos_right $ Q_pos _).mp $ one_half_pos.trans_le hk.1)
      (by linarith [(le_div_iff₀ $ Q_pos _).mp hk.1])
      $ (div_le_iff₀ $ Q_pos _).mp hk.2
  obtain ⟨h1, h2⟩ := hb n $ by rwa [mul_div_cancel_left₀ _ $ ne_of_gt $ Q_pos n]
  obtain ⟨h3, h4⟩ := hb (cellBand l.1) $ by rw [chartQ_transition outgoing.h_pos outgoing.h_lt_half (Q_pos _) (Q_pos _) ht, div_mul_eq_mul_div] at hq; exact hq
  have h5 : (n : ℝ) ≤ cellBand l.1 + 2 := by linarith
  have h6 : (cellBand l.1 : ℝ) ≤ n + 2 := by linarith
  norm_cast at h5 h6
  have hm4 : 4 ≤ cellBand _ := label_large l
  exact ⟨by omega, by grind [levels]⟩
section
variable (l : SignedLabel B N0) (n) {p : SlowPoint} (hp : p ∈ slowCarrier nominal region)
include hp
theorem near_of_closed_band
    (hq : chartQ h (nativeParameter l.1 n p) ∈ Icc (1 / 2 : ℝ) 2) : near l n := by
  have hm := ((nativeStrip_mem nominal region _).mp hp).1
  exact near_of_band l n hm.1 (Ioo_subset_Icc_self hm.2) hq
theorem attached_zero_inactive (hn : ¬near l n) {Y} :
    let y := (nativeParameter l.1 n p, Y)
    attachedRawVelocity l.2 l.1 y = 0 ∧ attachedRawPressure l.2 l.1 y = 0 := by
  intro y
  have hz := band_pair_zero_germ_factor _ slots.radius_pos radialVector temporalVector l.2 $ factor_zero_germ_band _ l.1 (x := y) (slowChange_time (Q_pos _) (Q_pos _) $ nativeStrip_time hp) (hn $ near_of_closed_band l n hp ·)
  simp [attachedRawVelocity, attachedRawPressure, nativeExtension, extension,
    ← bandPressure_eq, ← bandVelocity_eq, hz.2.eq_of_nhds, hz.1.eq_of_nhds]
end
section
variable (l : SignedLabel B N0) (n) {x} (hx : x ∈ strip.domain) (θ)
include hx
/-- Absolute and band copies sum to the same field on the strip. -/
theorem periodized_velocity_eq :
    periodized (A h) (fun l y ↦ complexify $ attachedRawVelocity l.2 l.1 y) l n x =
      (signedCoefficients l).amplitude n (x, θ) := by
  unfold periodized copySum copied copyPoint chartCopyPoint
  split_ifs with hn
  · simp_all [chartCoefficients, absoluteAmplitude, uncutAmplitude, smul_smul, ← tsum_const_smul'', coefficientScale,
      ratioPower, div_eq_mul_inv, rpow_neg (Q_pos _).le]
  · simp only [chartCoefficients, absoluteAmplitude, uncutAmplitude, nativeSlow_toAbsolute_eq_slowChange, (attached_zero_inactive l n hx hn).1]
    simp
end
def fullEnvelope (l : SignedLabel B N0) n (x : WavePoint) := envelope l n x.1
theorem pulseCoordinates_norm_le (L : Label B N0) :
    ‖pulseCoordinates L‖ ≤ (preparedFor B N0).M :=
  (clockDiv_norm_le _).trans $ max_le (preparedFor B N0).one_le_M $
    slotLengthInv_le _ slots.radius_pos L
theorem gaussian_polynomial :
    PolynomialJets (signDomain $ radialDomain
      (preparedFor B N0))
      (gaussian ·.1) :=
  Domain.Jets.congr (affine_profile profile_contDiff
    (JetBounds.compactSupport_bound profile_contDiff GaussianTailFlat.profile.hasCompactSupport)
    ((ContinuousLinearMap.snd ℝ SlowPoint ℝ).comp $ pulseCoordinates ·.1) 0 (p := 0) (preparedFor B N0).one_le_M
    (fun l _ _ ↦ by rw [pow_zero, mul_one]; exact norm_comp_contract_left (norm_snd_le ..) $ pulseCoordinates_norm_le l.1)) fun _ _ _ ↦ by simp; rfl
theorem chart_cut_field_uniform
    {a α f} {g : SignedLabel B N0 → ℕ → WavePoint → E}
    (hf : (signDomain $ radialDomain (preparedFor B N0)).Jets (nativeWeight α) f)
    (hs : ∀ l x, f l x ≠ 0 → x.2 ∈ (clockWindow l.1).core)
    (heq : ∀ l n {x}, x ∈ strip.domain → ∀ θ, periodized a f l n x = g l n (x, θ)) :
    UniformWaveClass (productStrip strip) fullEnvelope α
      (fun l n x ↦ chartCutoff l.2 l.1 n x • g l n x) :=
  (show UniformWaveClass (productStrip strip) fullEnvelope α
      fun l n x ↦ periodized a (fun l y ↦ gaussian l.1 y • f l y) l n x.1 from
    (copy_sum (T := fun _ _ ↦ id) copyCells (copied_support a fun l x ↦ hs l x ∘ right_ne_zero_of_smul)
      (copied_uniformLocalJets $ hf.polynomial_smul gaussian_polynomial)
      (fun l n x _ ↦ mul_nonneg (sqrt_nonneg _) $ envelope_nonneg ..)
      fun l n k x _ ↦ copyPatch_or_zero a _ l n k x).precomp_linear meanProjection).congr fun l n ⟨x, θ⟩ hx ↦ by
    rw [← heq l n (x := x) hx θ]
    unfold periodized copySum copied
    rw [← tsum_const_smul'']
    beta_reduce
    congr with k
    by_cases hz : f l (copyPoint l n k x) = 0
    · simp [hz]
    · rw [show chartCutoff l.2 l.1 n (x, θ) = gaussian l.1 (copyPoint l n k x) by
        simp [chartCutoff, periodicGaussian, (PeriodicPhaseAssembly.periodicClock_germ _ _ (clockWindow_injective _ _) k $ hs l _ hz).self_of_nhds]; rfl]
      split_ifs
      · module
      · simp
theorem chart_cut_amplitude_uniform :
    UniformWaveClass (productStrip strip) fullEnvelope (1 / 2)
      (fun l : SignedLabel B N0 ↦
        ((signedCoefficients l).withCutoff $ chartCutoff l.2 l.1).amplitude) :=
  chart_cut_field_uniform complex_velocity_native_jets (fun _ _ ↦ attachedComplexVelocity_core) periodized_velocity_eq
theorem chart_cut_pressure_uniform :
    UniformWaveClass (productStrip strip) fullEnvelope 1
      (fun l : SignedLabel B N0 ↦
        ((signedCoefficients l).withCutoff $ chartCutoff l.2 l.1).pressure) := by
  simpa [withCutoff] using chart_cut_field_uniform (a := 2 * A h)
    (stack_finite fun j ↦ (attachedRawPressure_regular B N0 j).1)
    (fun _ _ ↦ attachedRawPressure_core) fun l n x hx θ ↦ by
      unfold periodized copySum copied copyPoint chartCopyPoint
      split_ifs with hn
      · simp_all [chartCoefficients, absolutePressure, uncutPressure, ← tsum_const_smul'', coefficientScale,
          ratioPower, div_eq_mul_inv, rpow_neg (Q_pos _).le, mul_assoc]
      · simp only [chartCoefficients, absolutePressure, uncutPressure, nativeSlow_toAbsolute_eq_slowChange, (attached_zero_inactive l n hx hn).2]
        simp
section
variable (l : SignedLabel B N0) (n)
theorem fullEnvelope_nonneg x :
    0 ≤ fullEnvelope l n x := envelope_nonneg l n _
theorem fullEnvelope_le_one x :
    fullEnvelope l n x ≤ 1 := by
  by_contra! h
  obtain ⟨k, hk⟩ := not_forall_not.1 fun hc ↦ ne_of_gt (one_pos.trans h) $ (tsum_congr (ite_eq_right $ hc ·)).trans tsum_zero
  exact h.not_ge $ (copyEnvelope_eq_copy (envelope_separated l n) _ hk).trans_le $ referenceP_le_one
      (lam_pos _ _) (u_pos _ _) (L_pos _ _) hk.2
def angularFrequency (_n : ℕ) :=

  angularMode
    (preparedFor B N0) l.2 l.1
end
theorem tangent_block_uniform :
    (∀ i m, UniformWaveClass strip envelope (1 / 2)
      (fun l : SignedLabel B N0 ↦ fun n x ↦
        (blockOfCoefficients ((signedCoefficients l).withCutoff $ chartCutoff l.2 l.1) $ angularFrequency l).velocity n i m x)) ∧
    (∀ m, UniformWaveClass strip envelope 1
      (fun l : SignedLabel B N0 ↦ fun n x ↦
        (blockOfCoefficients ((signedCoefficients l).withCutoff $ chartCutoff l.2 l.1) $ angularFrequency l).pressure n m x)) :=
  ⟨fun i ↦ ((chart_cut_amplitude_uniform.clm $ proj i).precomp_linear zeroSection).conjugatePair 1,
    (chart_cut_pressure_uniform.precomp_linear zeroSection).conjugatePair 1⟩
section
variable (l : SignedLabel B N0) (n)
section
variable (k : Frequency) (x : WavePoint)
abbrev fullCopy := CopyChart.copyPoint l.2 l.1 n k x
abbrev fullCopy_smooth :=
  CopyChart.copyPoint_smooth l.2 l.1 n k
abbrev copyClock := clockReadout (fullCopy l n k x)
end
section
variable (i : CopyIndex B N0)
def phaseCell :=
  {x | near i.1 n ∧
    (fullCopy i.1 n i.2 x).1 ∈
      (preparedDomain B N0).carrier i.1.1 ∧
    (fullCopy i.1 n i.2 x).2 ∈ (clockWindow i.1.1).core}
def controlCell : Set WavePoint :=
  phaseCell n i ∩ {x | chartQ h (fullCopy i.1 n i.2 x).1 ∈ Icc (1 / 2 : ℝ) 2}
end
def fullStrip := productStrip strip

end

section
variable {i : CopyIndex B N0} {n} {x : WavePoint}
section
variable (hx : x ∈ fullStrip.domain)
include hx
theorem padded_phaseCell_maps
    (hc : x ∈ phaseCell n i)
    (hq : chartQ h (fullCopy i.1 n i.2 x).1 ∈ Ioo (1 / 4 : ℝ) 4) :
    copyClock i.1 n i.2 x ∈
      (reducedJetDomain paddedRegion).carrier i.1 :=
  have hr := copyPoint_radial i.1 n i.2 hx
  ⟨⟨hc.2.1, (nativeStrip_mem ..).mpr ⟨⟨hr.1, hq⟩, hr.2⟩⟩, (signedPhase i.1).interval i.1.1 hc.2.2.2⟩
theorem control_maps
    (hc : x ∈ controlCell n i) :
    copyClock i.1 n i.2 x ∈
      (reducedJetDomain paddedRegion).carrier i.1 :=
  padded_phaseCell_maps hx hc.1 (by cases hc; grind)
end
end

theorem slotCopy_jets {D} {f : SignedLabel B N0 → SlowPoint × ℝ → E} (hf : PolynomialJets D f)
    (hscale : ∀ l, D.scale l = S (cellBand l.1))
    {C : JetContext (ℕ × CopyIndex B N0) WavePoint}
    (hm : ∀ i x, x ∈ C.carrier i →
      near i.2.1 i.1 ∧ copyClock i.2.1 i.1 i.2.2 x ∈ D.carrier i.2.1)
    (hg : ∀ i x, x ∈ C.carrier i → fullStrip.slow i.1 ≤ C.growth i x) :
    WeightedJets C (fun _ _ ↦ 1) 0 (fun i x ↦ f i.2.1 (copyClock i.2.1 i.1 i.2.2 x)) :=
  copyReadout_jets hf (·.2.1)
    (L := meanProjection) (norm_fst_le ..) (fun _ ↦ norm_clockReadout_le) (fun i x hx ↦ (hm i x hx).imp_right (⟨hg i x hx, ·, trivial⟩))
    (fun i x hx ↦ (hscale _).trans_le $ ((le_max_right 1 _).trans (near_growth_le (hm i x hx).1)).trans $
        mul_le_mul_of_nonneg_left (hg i x hx) (by norm_num))
    (by simp)

section
variable {f : SignedLabel B N0 → SlowPoint × ℝ → E}
theorem polynomial_on_copy {K}
    (hf : PolynomialJets (reducedJetDomain paddedRegion) f)
    (hcell : ∀ n i x, x ∈ K n i → x ∈ phaseCell n i)
    (hmap : ∀ n i x, x ∈ fullStrip.domain → x ∈ K n i →
      copyClock i.1 n i.2 x ∈
        (reducedJetDomain paddedRegion).carrier i.1) :
    LocalUnweighted fullStrip K 0
      (fun n i x ↦ f i.1 (copyClock i.1 n i.2 x)) := by
  simpa [LocalUnweighted, IndexedJets, StripData.Jets, Pi.zero_def] using
    slotCopy_jets hf (fun _ ↦ rfl)
      (fun _ x hx ↦ ⟨(hcell _ _ x hx.2).1, hmap _ _ x hx.1 hx.2⟩)
      fun i x _ ↦ fullStrip.slow_le_growth ..
theorem polynomial_on_control
    (hf : PolynomialJets (reducedJetDomain paddedRegion) f) :
    LocalUnweighted fullStrip controlCell 0
      (fun n i x ↦ f i.1 (copyClock i.1 n i.2 x)) :=
  polynomial_on_copy hf (fun _ _ _ ↦ And.left) fun _ _ _ ↦ control_maps
end

end
section
variable (l : SignedLabel B N0) (n)
def normalScale :=
  normalWeight (Q n) (Q $ cellBand l.1)
    (carrier h n) $ carrier h $ cellBand l.1
def chartNormal :=
  (signedCoefficients l).normal fullStrip
    (PrimaryResidualClass.directions $ commonContext B) n
theorem fullCopy_eq_relative k x (hn : near l n) :
    fullCopy l n k x = (nativeParameter l.1 n x.1.1,
      (chartGeometry n l.2 l.1).coordinates k x.1.torusCoord) :=
  chart_nativePoint l.2 l.1 n (index_le hn.2) k x.1
end
abbrev a₀ := h / 2 + 1 / 2
def normalLower :=
  (1 / 2 : ℝ) * (1 / powerBound a₀)
theorem normalLower_pos : 0 < normalLower := by
  unfold normalLower powerBound
  positivity
theorem normalScale_bounds {l : SignedLabel B N0} {n} (hn : near l n) :
    normalLower ≤ normalScale l n ∧ normalScale l n ≤ 2 * powerBound a₀ := by
  simpa [normalScale_value]
    using! (ActualSignedGeometry.normalScale (fun _ _ ↦ near_distance) outgoing.h_nonneg).bounds l n hn
theorem local_constant {s}
    {I} {K : ℕ → I → Set WavePoint} {r : ℕ → I → ℝ} {C}
    (hC : 0 ≤ C) (hr : ∀ n i x, x ∈ s.domain → x ∈ K n i → |r n i| ≤ C) :
    LocalUnweighted s K 0 fun n i _ ↦ r n i :=
  index_const (p := 0) (by simp) hC fun _ i x hx ↦ by simpa using hr i.1 i.2 x hx.1 hx.2
theorem normalScale_local {K : ℕ → CopyIndex B N0 → Set WavePoint}
    (hnear : ∀ n i x, x ∈ K n i → near i.1 n) :
    LocalUnweighted fullStrip K 0 fun n i (_ : WavePoint) ↦ normalScale i.1 n :=
  local_constant (by unfold powerBound; positivity) fun n i x _ hx ↦
    have h := normalScale_bounds $ hnear n i x hx
    abs_of_pos (normalLower_pos.trans_le h.1) ▸ h.2
def normalFloor B N0 :=
  normalLower * min (phases B N0 0).b (phases B N0 1).b
theorem normalFloor_pos B N0 : 0 < normalFloor B N0 :=
  mul_pos normalLower_pos $ lt_min (phases ..).b_pos (phases ..).b_pos
theorem chart_normal_lower_on {i : CopyIndex B N0} {n x}
    (hc : x ∈ phaseCell n i) :
    normalFloor B N0 ≤ ‖chartNormal i.1 n x‖ := by
  unfold chartNormal normalFloor
  erw [(hc.2.elim $ chart_copy_normal_germ region _ _ _ _).eq_of_nhds, norm_smul]
  have hmin : ∀ j, min (phases B N0 0).b (phases B N0 1).b ≤ (phases B N0 j).b :=
    Fin.forall_fin_two.2 ⟨min_le_left .., min_le_right ..⟩
  gcongr
  exacts [le_min (phases ..).b_pos.le (phases ..).b_pos.le, (normalScale_bounds hc.1).1.trans $ le_norm_self _,
    (hmin _).trans $ (signedPhase i.1).normal_range.1 _ _ ⟨hc.2.1, (signedPhase i.1).interval i.1.1 hc.2.2.2⟩]
def cutCoefficients (l : SignedLabel B N0) :=
  (signedCoefficients l).withCutoff $ chartCutoff l.2 l.1
def actualFamily (i : CopyIndex B N0) := cutCoefficients i.1
abbrev directions := commonDirections
theorem actualFamily_normal_lower {i : CopyIndex B N0} {n x}
    (hc : x ∈ controlCell n i) :
    normalFloor B N0 ≤ ‖(actualFamily i).normal fullStrip (directions B) n x‖ :=
  chart_normal_lower_on hc.1
theorem carrier_le_band n : (carrier h n : ℝ) ≤ 2 * fullStrip.epsilon n ^ (-(1 / 2 : ℝ)) := by
  have he := fullStrip.epsilon_pos n
  rw [rpow_neg he.le, ← sqrt_eq_rpow, ← div_eq_mul_inv]
  exact (le_div_iff₀ $ sqrt_pos.mpr he).mpr $
    (Scaling.carrier_frequency_sqrt_bounds he).2.trans (by linarith [sqrt_le_one.mpr $ fullStrip.epsilon_le_one n])

theorem carrier_band : BandBound fullStrip (-(1 / 2 : ℝ))
    $ fun n ↦ (carrier h n : ℝ) :=
  ⟨2, zero_le_two, 0, by simpa using carrier_le_band⟩
theorem inverse_carrier_band : BandBound fullStrip (1 / 2 : ℝ)
    $ fun n ↦ 1 / (carrier h n : ℝ) := by
  convert harmonic_inverse_bandBound fullStrip 1 (by simp) using 3
  simp
  rfl
theorem inverse_carrier_local : LocalUnweighted fullStrip
    (controlCell (B := B) (N0 := N0)) (1 / 2 : ℝ)
    $ fun n _ (_ : WavePoint) ↦ 1 / (carrier h n : ℝ) :=
  inverse_carrier_band.jets _ _
theorem radius_unweighted : UnweightedClass fullStrip 0
    $ fun _ (x : WavePoint) ↦ x.1.1.1 :=
    (WeightedRadialPrimitive.radial_unweighted
        (fun _ ↦ movingStrip_radial_bounds outgoing.h_nonneg) contDiff_id).precomp_linear meanProjection
theorem actual_inputs_on {K : ℕ → CopyIndex B N0 → Set WavePoint}
    (hcell : ∀ n i x, x ∈ K n i → x ∈ phaseCell n i)
    (hmap : ∀ n i x, x ∈ fullStrip.domain → x ∈ K n i →
      copyClock i.1 n i.2 x ∈
        (reducedJetDomain paddedRegion).carrier i.1)
    {freq : ℕ → CopyIndex B N0 → ℝ}
    (hf : LocalUnweighted fullStrip K (-(1 / 2 : ℝ)) fun n i _ ↦ freq n i) :
    InputGeometry fullStrip K kappa (directions B)
      (fun i ↦ { (actualFamily i).backgroundOnly with frequency := (freq · i) }) :=
  have ho := CommonBaseContext.context_operator_bounds certificate modulation
    upper B region $ index_le_native h
  have lift {β f}

      (hf : UnweightedClass strip β f) :
      LocalUnweighted fullStrip K β (fun n _ x ↦ f n x.1) :=
    (show UnweightedClass fullStrip β (fun n x ↦ f n x.1) from
      hf.precomp_linear meanProjection).restrict_patch Prod.fst
  ⟨ho.kappa_nonneg,
    lift ho.radialProfile,
    ho.radialFrequency,
    ho.fastCoefficient,
    hf,
    radius_unweighted.restrict_patch Prod.fst,
    lift ho.invRadius,
    lift (radialBase_unweighted ..),
    lift (nativeBase_unweighted ..).1,
    lift (nativeBase_unweighted ..).2,
    by
      have hb := (normalScale_local (hcell · · · · |>.1)).coefficient_smul $
        polynomial_on_copy (native_phase_jets paddedRegion).1 hcell hmap
      simp at hb
      exact hb.congr_germ fun ⟨n, i⟩ x hc ↦ ((hcell n i x hc.2).2.elim $ chart_copy_normal_germ region _ _ _ _).symm,
    by
      have := ((local_constant (by unfold materialWeightBound powerBound; positivity) fun n i x _ hc ↦
          have h := active_materialWeight_bound _ n (hcell n i x hc).1.2
          abs_of_pos h.1 ▸ h.2).coefficient_smul $
        polynomial_on_copy (native_reduced_polynomial paddedRegion) hcell hmap).band_smul $ band_epsilon fullStrip
      norm_num [← mul_assoc] at this
      exact this.congr_germ fun i x ⟨hx, hk⟩ ↦
        (chart_defect_reduced_germ _ _ _ _ (nativeStrip_time hx) (nativeStrip_radius hx) (hcell _ _ x hk).2.2).symm⟩
theorem actual_local_inputs :
    InputBounds fullStrip (controlCell (B := B) (N0 := N0))
      (fun n i ↦ fullEnvelope i.1 n) (1 / 2 : ℝ) kappa (directions B) actualFamily :=
  ⟨actual_inputs_on (fun _ _ _ hx ↦ hx.1) (fun _ _ _ ↦ control_maps)
    (carrier_band.jets Prod.fst _), chart_cut_amplitude_uniform.restrict_patch (Prod.map id Prod.fst),
    by norm_num; exact chart_cut_pressure_uniform.restrict_patch (Prod.map id Prod.fst)⟩

theorem chart_normal_local : LocalUnweighted fullStrip (controlCell (B := B) (N0 := N0)) 0
    $ fun n i ↦ chartNormal i.1 n :=
  actual_local_inputs.normal

end ActualPrimaryBounds
-- === NavierStokes.ActualPhaseJetBounds ===
namespace ActualPhaseJetBounds
open CorrectionInitialization ActualPrimary ActualPrimaryBounds ChartScales PolynomialJets ActualSignedGeometry BaseChartJets ActualPhaseDefect CommonCoverClass ActualPrimaryCoherence PressureStream
export ActualPrimaryBounds (CopyIndex)
variable {B N0}
abbrev jetDomain : Domain (SignedLabel B N0) $ SlowPoint × ℝ :=
  phaseSlotDomain phaseSlowDomain
variable (l : SignedLabel B N0)
/-- Multiplying by the native band parameter makes both the axial and
the clock terms polynomially bounded in the same copy chart. -/
def nativeScaledPhase (z : SlowPoint × ℝ) :=
  let d := (signedPhase l).phase
  d.pz l.1 * z.1.2.2 + epsilon h (cellBand l.1) *
    (d.x0 l.1 * z.1.1 - z.2 * (d.p l.1 * d.F l.1 z.1 + d.pz l.1 * d.G l.1 z.1))
theorem nativeScaledPhase_polynomial :
    PolynomialJets (jetDomain (B := B) (N0 := N0)) nativeScaledPhase := by
  have hV (l : SignedLabel B N0) := (signedPhase l).openV l.1
  have ⟨hF,hG⟩ := phase_base_polynomial (D := phaseSlowDomain (B := B) (N0 := N0)) (fun _ ↦ rfl) fun _ _ ↦ id
  have hZ : PolynomialJets phaseSlowDomain (fun (_ : SignedLabel B N0) p ↦ p.2.2) := by
    apply linear ((snd ℝ ℝ ℝ).comp (snd ℝ ℝ R2)) (m := 0) (C := 5) (by norm_num)
    intro l p hp
    let q := PositiveRepresentatives.representative (PrimaryGeometryAssembly.referenceSet nominal) l.1.val
    have hq : q.2.2 ∈ Icc (-2 : ℝ) 2 := (PrimaryRepresentatives.referenceCompact_subset_box
      outgoing.h_nonneg outgoing.h_lt_half (NominalConeAssembly.activeLeft_pos nominal)
      (PrimaryGeometryAssembly.active_order (W := nominal)).le (PositiveRepresentatives.representative_mem _ l.1.val)).2.2
    have hS := PhysicalGraphBounds.S_ge_one l.1.val.property.1
    have hd := (PositiveRepresentatives.representative_enlarged_distance
      (PrimaryGeometryAssembly.referenceSet nominal) l.1.val (fun i ↦ (hp.1 i).le)).trans
      (div_le_self (by norm_num) (one_le_pow₀ hS))
    have hz : |p.2.2 - q.2.2| ≤ 3 := by
      simpa [Real.norm_eq_abs] using (norm_snd_le (p - q).2).trans ((norm_snd_le (p - q)).trans hd)
    simp only [pow_zero, mul_one]
    change |p.2.2| ≤ 5
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hz).1, hq.1],
      by linarith [(abs_le.mp hz).2, hq.2]⟩
  have con {f} := @phase_const_polynomial B N0 jetDomain f
  have hPz := con fun l ↦ (phaseData.constants l).2.2.1
  have hR := (linear (fst ℝ ℝ R2) (m := 0) one_le_phaseSize fun l p hp ↦
    by simpa using (phaseData.radius l p hp).2).lift_slot hV
  exact (hPz.mul_unit (hZ.lift_slot hV)).add $ (con fun l ↦ (phaseData.constants l).1).mul_unit $
    ((con fun l ↦ (phaseData.constants l).2.2.2).mul_unit hR).sub $
      (phase_slot_polynomial fun _ ↦ rfl).mul_unit $
        ((con fun l ↦ (phaseData.constants l).2.1).mul_unit $ hF.lift_slot hV).add $
          hPz.mul_unit $ hG.lift_slot hV
abbrev phaseIndex (B N0 : ℕ) := ℕ × CopyIndex B N0

variable (i : phaseIndex B N0) (n)
abbrev phaseEps := epsilon h (cellBand i.2.1.1)
abbrev scaledCopyPhase (i : phaseIndex B N0) (x : WavePoint) :=
  nativeScaledPhase i.2.1 (copyClock i.2.1 i.1 i.2.2 x)

abbrev phaseContext (B N0 : ℕ) :=
  ((bandContext 0 (univ : Set WavePoint)).reindex
    (Prod.fst : phaseIndex B N0 → ℕ)).on_patch fun i ↦ phaseCell i.1 i.2

def weightedPhase n
    x :=
  (signedCoefficients l).frequency n *
    (signedCoefficients l).phase n x

theorem normalized_phase_scale {n} {i : CopyIndex B N0} (hn : near i.1 n) :
    ‖(carrier h (cellBand i.1.1) : ℝ) / phaseEps (n,i)‖ ≤
      (2 * powerBound (2 * h)) * Q n ^ (-(2 * h)) := by
  let N := cellBand i.1.1
  have he := epsilon_pos h N
  rw [norm_of_nonneg $ by positivity, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_right (show _ ≤ 2 * (epsilon h N)⁻¹ by
    rw [← rpow_neg_one]
    exact (carrier_le_band N).trans $ mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge he (epsilon_le_one outgoing.h_nonneg N) $ by norm_num) zero_le_two) $ by positivity).trans
    $ by simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left (show epsilon h N ^ (-2 : ℝ) ≤ powerBound _ * Q n ^ (-(2 * h)) by
      rw [show -(2 * h) = h * -2 by ring, rpow_mul (Q_pos n).le, show 2 * h = -(h * -2) by ring]
      exact (near_distance hn).elim (epsilon_power_window · · _)) zero_le_two

theorem weightedPhase_fderiv_jets :
    WeightedJets (phaseContext B N0)
      (fun _ _ ↦ 1) (fun _ ↦ 2 * h) (fun i ↦ _root_.fderiv ℝ (weightedPhase i.2.1 i.1)) := by
  let C := phaseContext B N0
  have hr : WeightedJets C (fun _ _ ↦ 1) 0 scaledCopyPhase :=
    slotCopy_jets nativeScaledPhase_polynomial (fun _ ↦ rfl)
      (fun i _ hx ↦ let h := hx.2.2
        ⟨h.1, h.2.1, (signedPhase i.2.1).interval _ $ by simp; exact h.2.2.2⟩) (fun _ _ _ ↦ le_rfl)
  let L (i : phaseIndex B N0) := (phaseEps i * (signedPhase i.2.1).phase.p i.2.1.1) • snd ℝ MeanPoint ℝ
  have hL : WeightedJets C 1 0 (fun i _ ↦ L i) := WeightedJets.const_uniform L fun i ↦ by
    have he := epsilon_pos h (cellBand i.2.1.1)
    simp only [L, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos he]
    exact (mul_le_of_le_one_right (mul_nonneg he.le (abs_nonneg _)) (norm_snd_le ..)).trans $
      (mul_le_of_le_one_left (abs_nonneg _) (epsilon_le_one outgoing.h_nonneg _)).trans $
        (phaseData.constants i.2.1).2.1
  let a (i : phaseIndex B N0) := (carrier h (cellBand i.2.1.1) : ℝ) / phaseEps i
  refine (((hL.add hr.fderiv).index_smul a).reweight_factor (fun _ _ _ ↦ zero_le_one)
    (mul_nonneg zero_le_two (zero_le_one.trans $ powerBound_one _))
    (h := fun _ _ _ hx _ ↦ by simpa [a, C, JetContext.on_patch, JetContext.reindex] using normalized_phase_scale hx.2.2.1)).congr_germ ?_
  rintro ⟨n,i⟩ x hx
  let j : phaseIndex B N0 := (n,i)
  let Φ (y : WavePoint) := L j y + scaledCopyPhase j y
  have hφ : GermEq x (weightedPhase i.1 n) (a j • Φ) := by
    have hk : (carrier h n : ℝ) ≠ 0 := (chartCoefficients_frequency_pos i.1.2 i.1.1 n).ne'
    filter_upwards [chart_copy_phase_germ _ _ _ _ hx.2.2.2.2] with y hy
    change (carrier h n : ℝ) * (chartCoefficients i.1.2 i.1.1).phase n y = _
    rw [hy, show chartCopyPoint _ _ _ _ _ = fullCopy i.1 n i.2 y from rfl]
    simp [← mul_assoc, Φ, L, a, j, nativePhase, PhaseCalculus.phase, scaledCopyPhase, nativeScaledPhase]
    field_simp [(epsilon_pos ..).ne']
    ring
  filter_upwards [hφ.fderiv (𝕜 := ℝ), HarmonicCalculus.eventually_differentiableAt $ hr.smoothAt j x hx] with y he hy
  rw [he, fderiv_const_smul_field]
  exact congrArg _ ((L j).hasFDerivAt.add hy.hasFDerivAt).fderiv.symm

theorem weightedPhase_contDiffOn :
    SmOn (weightedPhase l n) fullStrip.domain :=
  contDiffOn_const.mul $ (chart_phase_smooth _ _ n).mono $ piece_domain_positive region
end ActualPhaseJetBounds
end NavierStokes
end
