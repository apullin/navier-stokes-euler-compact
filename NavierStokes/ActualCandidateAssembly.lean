import NavierStokes.ActualCyclePreservation

/-!
# Actual candidate assembly

Polar coverage, base velocity and physical stage bounds, cycle residual bounds, carrier and wave
supports, particular label and mode bounds, glued stage estimates, offplane jet extensions, and
the construction of the candidate stages with their signed curls.
-/

open NavierStokes.CorrectionInitialization.ActualPrimary (standardStrip signedCoefficients)
open NavierStokes.ActualCurrentParticularPhysical (actualBandGraph)
open NavierStokes.PhysicalCurlCovariance
  (cartesianDomain cartesianDomain_open polarCoordinates_back polarCoordinates_valid)
open NavierStokes.ActualWaveRegularityData (positiveDomain_chart)
open NavierStokes.HarmonicWaveInteraction (phaseAngle)
attribute [local simp] Prod.slowPair Prod.torusCoord
open scoped BigOperators ContDiff Topology

noncomputable section
namespace NavierStokes
open ChartScales CorrectionInitialization.ActualPrimary ValidDyadicBandCover PhysicalClassBounds CylindricalResidual VariableGaugeMean HarmonicResidual ActualIterationLedger Function ProblemStatement Filter PhysicalMeanJetBounds PrimaryTargetBounds Real PhysicalGraphBounds PolarCharts
-- === NavierStokes.ResidualPolarGraph ===
namespace ResidualPolarGraph
theorem eventually_chartDomain {a} j n {w}
    (hw : scaledRadial n w ∈ chartDomain a j) :
    ∀ᶠ z in 𝓝 w, scaledRadial n z ∈ chartDomain a j :=
  ((chartDomain_open a j).preimage (scaledRadial n).continuous).mem_nhds hw
end ResidualPolarGraph

-- === NavierStokes.PhysicalResidualJetBounds ===
namespace PhysicalResidualJetBounds
open ContinuousLinearMap
variable (a h j n)
abbrev Components := R3
def vectorMap : LinR Components Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
@[simp] theorem vectorMap_apply v i : vectorMap v i = v i := rfl
def residualDegree h := 2 * CoordinateAlgebra.A h + 1 / 2
theorem physical_vector_of_components {Q} (hQ : 0 < Q) h θ
    a R
    (ha : ∀ i, a i = Q ^ residualDegree h * frame (-θ) R i) :
    R = Q ^ (-residualDegree h) • frame θ (vectorMap a) := by
  rw [show vectorMap a = Q ^ residualDegree h • frame (-θ) R by
      ext i
      simp_all, map_smul, frame_inverse', smul_smul,
    ← rpow_add hQ]
  simp
/-- Lift the mean graph by attaching the chosen physical angle. -/
def polarLift (a : ℝ) (j : Index) (x : CartesianPoint) : WavePoint :=
  (cylindricalMap x, (chart a j x.1.1).2)

abbrev polarGraph (w : SpaceTime) : WavePoint :=
  polarLift a j (commonLift h n w)

theorem polarLift_smooth {a} (ha : 0 < a) j {x : CartesianPoint} (hx : x.1.1 ≠ 0) :
    SmAt (polarLift a j) x :=
  (cylindricalMap_smooth hx).prodMk ((chart_contDiff ha j).snd.comp contDiff_fst.fst).contDiffAt
section
variable {D F ι}
abbrev supportedContext [TopologicalSpace D] [Zero F]
    N U (a : ι → ℕ → D → F) :=
  ((bandContext N U).reindex (Prod.fst : ℕ × ι → ℕ)).on_patch fun i ↦ tsupport (a i.2 i.1)

abbrev CarrierJets [NormedAddCommGroup D] [NormedSpace ℝ D] [Zero F]
    N U β (a : ι → ℕ → D → F) (u : ι → ℕ → D → ℂ) :=
  WeightedJets (supportedContext N U a) (fun _ _ ↦ 1) (β * ·) (fun i ↦ u i.2 i.1)

end
open WeightedJets in
theorem modulate_chart_jets {D E ι} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    {N U gain β} {a : ι → ℕ → D → E} {u}
    (ha : ChartJets N U Prod.fst gain (fun i : ℕ × ι ↦ a i.2 i.1)) (hu : CarrierJets N U β a u) :
    ChartJets N U Prod.fst (fun m ↦ gain m - β * m) (fun i x ↦ u i.2 i.1 x • a i.2 i.1 x) :=
  (show WeightedJets (supportedContext N U a) (fun _ _ ↦ 1) (fun m ↦ -(gain m - β * m)) _ from by
    simpa [sub_eq_add_neg] using bilinear hu (on_patch ha _) (lsmul ℝ ℂ)).reweight_flat (by simp)
    (fun i x hx ↦ (em (x ∈ tsupport (a i.2 i.1))).imp
      (fun h ↦ ⟨hx.1, hx.2, h⟩) fun h ↦ JetBounds.FlatAt.of_germ
        (notMem_tsupport_iff_eventuallyEq.mp fun hn ↦ h (tsupport_smul_subset_right _ _ hn)))
    fun _ p ↦ ⟨1, zero_le_one, p, by simp [JetContext.factor, JetContext.on_patch]⟩

def residual (u : VelocityField) (p : PressureField) : SpaceTime → Space :=
  fun w ↦ navierStokesResidual u p w.1 w.2
def physicalLoss h β m :=
  β * m + loss (residualDegree h) m
end PhysicalResidualJetBounds

-- === NavierStokes.ActualPolarCoverage ===
namespace ActualPolarCoverage
open Set PhysicalWaveSum LocalSignedRequest NominalConeAssembly PhysicalResidualJetBounds SlowBorelBase ActualInitialization
def active :=
  {w | (cartesianChart h w).2.1 ∈
    Icc (activeLeft nominal)
      (activeRight nominal)}
abbrev inner := leftRadius nominal / 4
abbrev outer := 2 * rightRadius nominal
open ActualWaveRegularityData (positiveDomain positiveDomain_open)
theorem inner_pos : 0 < inner := div_pos (leftRadius_pos nominal) (by norm_num)
def profileRadius h (w : SpaceTime) :=
  AnnularEndpoint.radius w / sqrt (physicalQ h w)
variable {w : SpaceTime}
theorem graph_profileRadius_eq {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) n (hw : w ∈ preterminal) :
    (graph h n w).radialCoord / qLength (2 * h) (graph h n w).slowPair = profileRadius h w := by
  rw [qLength, graph_q_eq hh hh1 n hw, sqrt_div $ le_of_lt $ physicalQ_pos hh hh1 hw, graph_eq_meanChart]
  change radius (radialProjection w) / sqrt (Q n) / _ = _
  unfold profileRadius AnnularEndpoint.radius
  field_simp [ne_of_gt $ sqrt_pos.mpr $ Q_pos n]
section
variable (hw : w ∈ preterminal)
include hw
theorem profileRadius_mem_iff_active :
    profileRadius h w ∈ Icc (leftRadius nominal) (rightRadius nominal) ↔ w ∈ active := by
  have hr : 0 ≤ profileRadius h w := div_nonneg (radius_nonneg _) $ sqrt_nonneg _
  have e : profileRadius h w ^ 2 / 2 = (cartesianChart h w).2.1 := by
    rw [profileRadius, div_pow, sq_sqrt (physicalQ_pos hpos hhalf hw).le, AnnularEndpoint.radius, radius_sq, div_right_comm]
    rfl
  grind [active, leftRadius, rightRadius, sqrt_le_left, le_sqrt, LeadingStressWeights.activeRight_pos]
theorem axis_not_active
    (ha : radialProjection w = 0) : w ∉ active := by
  simp [← profileRadius_mem_iff_active hw, profileRadius, AnnularEndpoint.radius, radius, ha, leftRadius_pos]
end
theorem mem_closure_liftStrip {x} (hx : x ∈ geometry.domain) (hr : (profileMap geometry.coord x).radialCoord ∈ Icc geometry.patch.a geometry.patch.b)
    theta :
    (x, theta) ∈ closure (liftDomain geometry.strip.domain) :=
  let ell := sqrt $ MeanRankUpdate.chartQ geometry.coord x
  have hell := sqrt_pos_of_pos $ geometry.region.chartQ_pos hx
  let f r := (((r * ell, x.slowPair), x.2), theta)
  (show f (x.radialCoord / ell) = (x, theta) by grind) ▸ ContinuousWithinAt.mem_closure (by fun_prop)
    (show x.radialCoord / ell ∈ closure (Ioo geometry.pa geometry.pb) from closure_Ioo geometry.patch.a_lt_b.ne ▸ hr)
    fun r hr ↦ (movingStrip_domain geometry.region geometry.pb geometry.a_pos geometry.left_pos geometry.right_pos geometry.scaleBounds _).mpr
      ⟨hx, by rwa [← mul_div_cancel_right₀ r hell.ne'] at hr⟩
theorem selected_mean_domain n {w} (hw : w ∈ preterminal)
    (hqQ : physicalQ h w < 2 * Q n)
    (hQq : Q n < 2 * physicalQ h w) :
    graph h n w ∈ geometry.domain := by
  refine ⟨graph_time_pos _ n hw, ?_⟩
  rw [graph_q_eq hpos hhalf n hw, mem_Ioo, lt_div_iff₀ (Q_pos n), div_lt_iff₀ (Q_pos n)]
  constructor <;> linarith
open ValidDyadicBandCover (band jetContext) in
theorem polar_chart_jets {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N U gain degree} {k : I → ℕ}
    {f : I → WavePoint → E} {g : I → SpaceTime → F}
    (hN : 4 ≤ N) (hf : ChartJets N U k gain f) (hU : liftDomain standardStrip.domain ⊆ U)
    (hs : ∀ i, SmOn (f i) positiveDomain)
    (T : ℕ → CartesianPoint → LinR E F)
    (hT : UniformlyBoundedJets (fun _ ↦ cylindricalDomain inner outer) T)
    (read : ∀ i w j, w ∈ band h (k i) → N ≤ k i →
      scaledRadial (k i) w ∈ annulus inner outer →
      scaledRadial (k i) w ∈ chartDomain inner j →
      polarGraph inner h j (k i) w ∈ positiveDomain →
      GermEq w (g i) (chartReadout h (k i) degree (polarLift inner j) (T (k i)) (f i)))
    (off : ∀ i w, w ∈ band h (k i) → N ≤ k i → w ∉ active → GermEq w (g i) 0) :
    ((jetContext h N).reindex k).GainJets (fun m ↦ gain m - loss degree m) g := by
  refine chart_jets outgoing.h_nonneg hhalf.le inner_pos
    hN hf (polarLift inner ∘ Prod.snd) (T ∘ Prod.fst)
    (polarLift_smooth inner_pos ·.2) (hT.reindex Prod.fst)
    ((WeightedJets.fderiv_prodMk ((cylindricalMap_deriv_jets inner_pos).reindex fun _ : Index ↦ ())
      (cylindricalLift_jets_family inner_pos fun j ↦ (chart_contDiff inner_pos j).snd.contDiffOn).fderiv
      fun j _ hx ↦ polarLift_smooth inner_pos j (annulus_axisFree inner_pos hx.1)).reindex Prod.snd) ?_ off
  rintro i w ⟨hp, h1, h2⟩ hn ha
  have hr := graph_profileRadius_eq hpos hhalf (k i) hp ▸ (profileRadius_mem_iff_active hp).mpr ha
  have ha' := annulus_of_radius_div (leftRadius_pos nominal).le (rightRadius_pos nominal).le (graph_length_bounds hpos hhalf _ hp (by linarith) $ by linarith) hr
  obtain ⟨j, hj⟩ := annulus_covered inner_pos ha'
  have hd := selected_mean_domain _ hp h2 $ by linarith
  refine ⟨ha', (_, j), (hs i).contDiffAt_open positiveDomain_open ?_, closure_mono hU $ mem_closure_liftStrip hd hr _,
    read i w j ⟨hp, h1, h2⟩ hn ha' (sector_subset_chartDomain inner_pos j hj) ?_⟩ <;>
  exact ⟨hd, (div_pos_iff_of_pos_right $ graph_length_pos hpos hhalf _ hp).1 $ (leftRadius_pos nominal).trans_le hr.1⟩
end ActualPolarCoverage

end NavierStokes
end

noncomputable section
namespace NavierStokes
open Filter Function Set ProblemStatement WeightedClasses ActualCarrierGeometry ActualCoreSupport ActualCurrentParticularPhysical ActualCycleParameters ActualInitialization ActualIterationLedger ActualMeanPhysicalData AssembledSlowBase BaseExterior CorrectionInitialization CorrectionState CutStageEstimates DiagonalJetBounds FinalSlowBase HarmonicSourceSupport MixedDiagonalResidual ParticularWaveAssembly PhysicalCurlCovariance PhysicalParticularWave PhysicalResidualBridge PrimaryTargetBounds Real ResidualPolarGraph SpatialCurl HarmonicCalculus PhysicalGraphBounds PhysicalPolarChart LabelSumBounds ActualPhaseJetBounds CommonWindow
-- === NavierStokes.ActualBaseVelocityBounds ===
section
open PhysicalWaveSum
def endpoint :=
  𝓝[SpacetimeEndpoint.openPast 1] (1, (0 : Space))
theorem endpoint_past : ∀ᶠ z in endpoint, z.1 < 1 :=
  eventually_nhdsWithin_of_forall fun _ ↦ And.left
theorem endpoint_q_small {h} (hh : 0 < h) (hh1 : h < 1 / 2) :
    ∀ᶠ z in endpoint, 0 < physicalQ h z ∧
      physicalQ h z ≤ 1 := by
  filter_upwards [endpoint_past, (AnnularEndpoint.physicalQ_tendsto_zero hh hh1 rfl).eventually $ gt_mem_nhds zero_lt_one] with z hz hq
  exact ⟨physicalQ_pos hh hh1 hz, hq.le⟩

end

-- === NavierStokes.CurrentPhysicalChartJets ===
namespace CurrentPhysicalChartJets
open ContinuousLinearMap

def realVectorCLM :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp $
    pi fun i ↦ Complex.reCLM.comp $ proj i
theorem realVectorCLM_apply z : realVectorCLM z = realVector z := by
  ext i
  simp [realVectorCLM]
abbrev potentialReadout (x : CartesianPoint) : LinR ComplexVector Space :=
  (rotationMap x.1.1).comp realVectorCLM
end CurrentPhysicalChartJets

namespace ResidualPolarGraph
open ChartScales PolarCharts

variable {a w} (n)
theorem physical_chart_mem {i} (hw : scaledRadial n w ∈ chartDomain a i) :
    w ∈ cartesianDomain (sqrt (Q n) * a) i :=
  (radialProjection_eq_sqrt_smul n w ▸ chartDomain_smul i (sqrt_pos.mpr $ Q_pos n) hw :)
open ActualPrimary PhysicalResidualJetBounds ActualMeanPotentialRealization in
theorem commonGraph_polar (ha : 0 < a) i (hw : scaledRadial n w ∈ chartDomain a i) :
    (actualBandGraph n).map (polarCoordinates (sqrt (Q n) * a) i w) =
      polarGraph a h i n w := by
  have hq := sqrt_pos.mpr (Q_pos n)
  rw [actualBandGraph, wavePoint_eq_graph (mul_pos hq ha) h n (physical_chart_mem n hw)]
  exact Prod.ext rfl (radialProjection_eq_sqrt_smul n w ▸ (show (chart (_ * a) i (_ • _)).2 = (chart a i _).2 by
    rw [chart_eq_localChart (mul_pos hq ha) i (chartDomain_smul i hq hw),
      chart_eq_localChart ha i hw]
    simp [localChart_apply, rotate_smul, mul_div_mul_left _ _ hq.ne']) :)

end ResidualPolarGraph

open ResidualStability in
theorem spatialCurl_add_on {U} (hU : IsOpen U)
    {A B} (hA : SmOn A U) (hB : SmOn B U) :
    EqOn (spatialCurl fun w ↦ A w + B w)
      (fun w ↦ spatialCurl A w + spatialCurl B w) U := fun w hw ↦ by
  simp [spatialCurl_eq_full, (hA.contDiffAt_open hU hw).diffAt, (hB.contDiffAt_open hU hw).diffAt, fderiv_fun_add]

open StageBundle in
theorem CutStageEstimates.FieldControl.velocity {h qbig} {f : Field} {r R}
    (hf : FieldControl h qbig f r) (hU : IsOpen (physicalSublevel h qbig))
    (hcurl : ∀ m, R m ≤ r (m + 1)) (hdir : ∀ m, R m ≤ r m) :
    FieldControl h qbig (MixedDiagonalResidual.velocity f) R :=
  ((spatialCurl (hf.clm potential) hU).weaken hcurl).add $ weaken (hf.clm direct) hdir

namespace MixedFiniteBackground
def loss (Lzero L : Nseq) m := max (Lzero m) $ velocityLoss L L m

end MixedFiniteBackground

-- === NavierStokes.InitializedPhysicalBackground ===
namespace InitializedPhysicalBackground

theorem endpoint_sublevel {h qbig} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hqbig : 0 < qbig) :
    ∀ᶠ w in endpoint,
      w ∈ physicalSublevel h qbig :=
  endpoint_past.and $ (AnnularEndpoint.physicalQ_tendsto_zero hh hh1 rfl).eventually $ gt_mem_nhds hqbig
end InitializedPhysicalBackground

-- === NavierStokes.ActualPhysicalStageBounds ===
namespace ActualPhysicalStageBounds
open ChartScales PhysicalMeanJetBounds Atlas
variable {qbig : ℝ} {V : Type*}

section
open CorrectionInitialization.ActualPrimary GaugeMomentBalances LocalMeanPhysicalBounds
variable {degree N f}
  (hN : 4 ≤ N) (hq : qbig ≤ Q N)
  (C : OverlapLaw standardRegion.carrier degree f)
  (H : MovingField standardRegion commonGauge.inner commonGauge.outer f)
  {α : ℝ} (HJ : MeanClass ActualInitialMean.strip α f)

private abbrev readoutControl {F} [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  band_control (V := F) outgoing.h_pos outgoing.h_lt_half (leftRadius_pos nominal)
    (radii_ordered nominal) hN hq (fun _ _ hw ↦ (Atlas.band_iff.mp hw).2)
    (compatible C) (fun n _ ↦ H.supported n) (initial_nativeJets_of_class H HJ)

include hN hq C H HJ in
theorem angularControl :
    FieldControl h qbig (angularField N degree f) (fun m ↦ h * α - loss degree m) :=
  readoutControl hN hq C H HJ
    (angularReadout ∘ radialProjection) (fun y ↦ angularReadout y.1.1)
    (by
      simp only [angularReadout_eq]
      exact rotationReadout_jets ActualPolarCoverage.inner_pos
        $ ContinuousLinearMap.toSpanSingleton ℝ $ coordinateVector 1)
    fun n w ↦ by
      simp only [comp_apply, angularReadout_eq, commonLift,
        scaledRadial, smul_apply, rotationMap_smul
          $ rpow_pos_of_pos (Q_pos n) _]

end
export CutStageEstimates (FieldControl)
end ActualPhysicalStageBounds

namespace ActualCycleResidualBounds
open ActualPrimary
def actualBasePressure B n :=
  ActualBaseResidual.basePressure certificate modulation upper B n
end ActualCycleResidualBounds

section
open PhysicalWaveSum ActualPolarCoverage ActualPrimary ChartScales TailGaugePotential StageBundle
variable {w}
def exteriorDomain Nr :=
  {w | w ∈ preterminal ∧ w ∉ active} ∩
    physicalSublevel h (Q Nr)
theorem activeExterior_open : IsOpen {w | w ∈ preterminal ∧ w ∉ active} :=
  BaseResidual.chartedDomain_isOpen hpos hhalf
    (isClosed_Icc.preimage continuous_fst).isOpen_compl
abbrev baseFields B :=
  pack (finalPotential certificate modulation upper B) 0
    $ pressure certificate modulation upper B

abbrev ExteriorStages B Nr (S : ℕ → Field) :=
  ∀ w ∈ exteriorDomain Nr, ∀ j, S j w = if j = 0 then baseFields B w else 0

theorem exterior_prefix {B Nr} {S} (H : ExteriorStages B Nr S)
    J (ht : w ∈ preterminal) (hq : physicalQ h w < Q Nr) (hout : w ∉ active) :
    let f := uncutPrefix S $ J + 1
    velocity f w = velocity certificate modulation upper B w ∧
      StageBundle.pressure (f w) = pressure certificate modulation upper B w := by
  have hw : w ∈ exteriorDomain Nr := ⟨⟨ht, hout⟩, ht, hq⟩
  intro f
  have he : EqOn f (baseFields B) $ exteriorDomain Nr := by
    intro y hy
    simp_all [f, uncutPrefix]
  exact ⟨(congrArg₂ _ (SolenoidalDiagonal.spatialCurl_eq_of_eventuallyEq $ (he.eventuallyEq_of_mem $
      (activeExterior_open.inter $ physicalSublevel_open hpos hhalf _).mem_nhds hw).fun_comp _) $ congrArg direct $ he hw).trans $ (add_zero _).trans
      $ finalPotential_sameCurl certificate modulation upper B ht,
    congrArg _ $ he hw⟩
end
namespace ActualPhysicalPrefixFields
open PolarCharts ActualCycleResidualBounds CyclePhysicalPrefixes ChartScales CorrectionInitialization.ActualPrimary
def source n :=
  ScaledGraph.source (actualBandGraph n)
    ActualWaveRegularityData.positiveDomain
def cartesianChartDomain qbig n a i :=
  physicalSublevel h qbig ∩
    (cartesianDomain a i ∩
      (polarCoordinates a i) ⁻¹' source n)
theorem cartesianChartDomain_open qbig n {a} (ha : 0 < a) i :
    IsOpen $ cartesianChartDomain qbig n a i :=
  (physicalSublevel_open hpos hhalf qbig).inter
    $ (cartesianDomain_open a i).inter
      $ ((actualBandGraph n).source_open (rpow_pos_of_pos (Q_pos n) _)
        ActualWaveRegularityData.positiveDomain_open).preimage (polarCoordinates_smooth ha i).continuous
def chartFields (B : ℕ) (s : State MeanPoint) (a : ℝ) (i : Index)
    (n : ℕ) : SpaceTime → Space × ℝ := fun w ↦
  chartReadout a i (actualBandGraph n) w (stateFields (commonContext B) (actualBasePressure B n) s n)

def cycleFields B N0 a i n j :=
  chartFields B (ActualCycleCoherence.state B N0 j).state a i n

def StageRealizations B N0 Nr qbig (S : ℕ → StageBundle.Field) :=
  ∀ n ≥ Nr, ∀ a > 0, ∀ i k,
    EqOn (realize $ S k) (increment (cycleFields B N0 a i n) k) $ cartesianChartDomain qbig n a i

end ActualPhysicalPrefixFields

-- === NavierStokes.ActualCycleResidualBounds ===
namespace ActualCycleResidualBounds
open ActualPrimary hiding Label geometry
open ActualPhysicalPrefixFields CoordinateAlgebra ActualMeanPotentialRealization CorrectionStep PhysicalResidualJetBounds PhysicalWaveSum ActualInitialExcluded ActualPrimaryCovariance CylindricalResidual DiagonalResidual GlobalBaseError HarmonicFields LocalResidualGrouping NominalConeAssembly ActualPolarCoverage HarmonicResidual OutgoingTail
open ActualInitialization hiding geometry
open ChartScales PhysicalResidualBridge.ScaledGraph
variable {N0} {E : Type} {N} {B}
abbrev Index := ActualInitialization.Index
export ActualInitialExcluded (labelCarrier labelCarrier_closed)
def source (x : ActualCycleState B N0) (l : Index B N0) :=
  residualBlock (commonContext B) x.state
    (x.blocks l) (x.gaussian l) $ 0
open WeightedRadialPrimitive in
/-- Flatness at the radial edges absorbs the strip's inverse distance factors. -/
theorem native_of_class {D : Type} {F ι}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup F] [NormedSpace ℝ F]
    χ {band} {a : ι → D → F} {w} {α c : ℝ}
    (ha : (standardStrip.pullback χ).Jets band (fun _ ↦ univ) w α a)
    (hc : 0 < c) (hw : ∀ i x, χ x ∈ standardStrip.domain → w i x ≤ standardStrip.zeta (χ x) ^ c) :
    ChartJets 4 (standardStrip.pullback χ).domain band (fun _ ↦ h * α) a :=
  flat_band_jets ha _
    geometry.left_pos geometry.right_pos hc (fun _ hx ↦ ⟨logPosition_mem geometry.patch.a_pos hx.2.1, rfl⟩) hw
    (fun _ _ hx _ ↦ .inl ⟨hx, trivial⟩)
    Q_pos (fun _ n _ ↦ (rpow_mul (Q_pos n).le h α).ge) $ by
      intros
      rfl

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
@[local fun_prop] theorem smoothAlong
    {U} {V : E → E} {f : E → ℝ} (hU : IsOpen U)
    (hV : ContDiffOn ℝ ∞ V U) (hf : ContDiffOn ℝ ∞ f U) :
    ContDiffOn ℝ ∞ (along V f) U := contDiffOn_along hU hV hf
theorem graphResidual_smooth {U}
    (hU : IsOpen U) ε {R} {Vr Vth Vz Vt}
    {a : E → R3} {p} (hR : SmOn R U) (hRne : ∀ z ∈ U, R z ≠ 0)
    (hr : SmOn Vr U) (hth : SmOn Vth U) (hz : SmOn Vz U) (ht : SmOn Vt U)
    (ha : ∀ i, SmOn (a · i) U) (hp : SmOn p U) :
    SmOn (graphResidual ε R Vr Vth Vz Vt a p) U := by
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i
  all_goals simp [graphResidual_apply, LinearWaveResidual.transport, LinearWaveResidual.gradient,
    cylindricalVectorLaplacian, cylindricalLaplacian, angularGenerator]
  all_goals fun_prop (disch := simp_all)
end
theorem oscillation_tsupport_carrier {l : Index B N0} {n}
    {b : HarmonicBlock MeanPoint}
    (hb : ∀ z ∈ geometry.domain, z ∉ labelCarrier l n →
      ∀ i j, b.velocity n i j z = 0)
    {z} (hz : z ∈ liftDomain standardStrip.domain)
    (hs : z ∈ tsupport (b.oscillation n)) : z.1 ∈ labelCarrier l n := by
  contrapose! hs
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [((geometry.domain_open.inter (labelCarrier_closed l n).isOpen_compl).preimage continuous_fst).mem_nhds ⟨geometry.strip_subset hz, hs⟩] with y hy
  ext i
  simp_all [HarmonicBlock.oscillation, field, evaluate, Finsupp.sum]
open ActualPrimaryBounds in
theorem weightedCarrierJets {F} [Zero F] {U : Set WavePoint}
    (hU : IsOpen U) (hmap : U ⊆ fullStrip.domain) (c : ℝ)
    {a : Index B N0 → ℕ → WavePoint → F}
    (cover : ∀ l n x, x ∈ U →
      (∃ k, x ∈ phaseCell n (l, k)) ∨ (a l n =ᶠ[𝓝 x] 0)) :
    CarrierJets 4 U (2 * h) a
      (fun l n x ↦ character c (weightedPhase l n x)) := by
  let T := supportedContext 4 U a
  simpa [CarrierJets, Pi.one_def] using (show WeightedJets T (fun _ _ ↦ 1) (fun _ ↦ 2 * h)
      (fun i ↦ fderiv ℝ _) from
    weightedPhase_fderiv_jets.of_copy_germs (by simp) fun i x hx ↦
      (cover i.2 i.1 x hx.1).imp
        (Exists.imp fun _ hk ↦ ⟨⟨trivial, Nat.zero_le _, hk⟩, .rfl⟩)
        fun hz ↦ (notMem_tsupport_iff_eventuallyEq.mpr hz hx.2.2).elim).comp_fderiv
    (fun i x hx ↦ ((weightedPhase_contDiffOn i.2 i.1).mono hmap).contDiffAt_open hU hx.1)
    (fun _ _ _ ↦ (character_smooth c).contDiffAt) (by simp)
    (T.profile_prefix (fun j ↦ ⟨|c| ^ j, fun t ↦ (norm_character_jet ..).le⟩) _)
    fun _ _ _ _ ↦ one_le_rpow_of_pos_of_le_one_of_nonpos (Q_pos _) (Q_le_one _)
      $ by linarith [hpos]

open CyclePhysicalPrefixes (polarVelocityMap velocityMap) in
theorem chart_curl_eq {n} {a} i {w}
    {P} {v : WavePoint → R3}
    (hcurl : ∀ k, frame (-((polarCoordinates a i w).2 1)) (spatialCurl P w) k =
      Q n ^ (-A h) * v (ScaledGraph.map (actualBandGraph n) $ polarCoordinates a i w) k) :
    spatialCurl P w = polarVelocityMap a i (velocityMap (actualBandGraph n) v) w := by
  change _ = frame _ _
  rw [← show _ = velocityMap _ v _ by
    ext k
    exact (hcurl k).trans (velocity_apply (actualBandGraph n) ..).symm]
  simp [polarCoordinates, frame_inverse']
def fixedLoss m := physicalLoss h (2 * h) m
open ActualCyclePreservation StageBundle ValidDyadicBandCover BaseResidual HarmonicMeanInteraction PhysicalMeanJetBounds ActualCycleCoherence ActualBaseResidual LiftedMeanResidual ActualInitialCoherence PolarCharts in
theorem finite_residual_rates {B qbig} {S}
    (hGeom : geometricThreshold ≤ N0) (hN : 4 ≤ N)
    (hfloor : 2 * Q N ≤ qbig) (hs : ∀ k, SmOn (S k) $ physicalSublevel h qbig)
    (d : StageRealizations B N0 N qbig S) (he : ExteriorStages B N S) :
    ∀ J m, let f := uncutPrefix S (J + 1)
      JetRate originPast (physicalQ h)
        (residual (velocity f) $ pressure ∘ f) m
        $ gain h J - fixedLoss m := by
  intro J m f
  have H := state_invariant B N0 hGeom J
  have hP := H.primitives.pressure geometry.inner_pos geometry.exponent_pos geometry.length_eq H.pressure_reconstructed
  have := hpos
  let M := N + 1
  have hbase : (state B N0 J).state.errors.base = baseError B :=
    J.rec (initialized_fields B N0).2.2.1 fun _ ih ↦ (CycleParameters.next_base_error _ _).trans ih
  set x := state B N0 J
  open ContinuousLinearMap GaugeRadialResidualBounds MeanIncrementBounds WeightedJets in
  have hmean : ChartJets 4 standardStrip.domain id (fun _ ↦ h * (1 + sigma J))
      (x.state.meanGoodResidual $ commonContext B) := by
    apply WeightedJets.pi
    intro i
    refine native_of_class (.id ℝ _) (?_ : MeanClass standardStrip _ _) zero_lt_one fun _ _ _ ↦ by simp
    fin_cases i
    · apply class_congr $ sub ((radialMinusAlias_class _ _
        geometry.inner_pos geometry.exponent_pos _ _ _ _ _ geometry.length_eq _ _
        H.primitives (graphOperators_dr _ 1 1 0 0 0 _)
        H.pressure_reconstructed $ H.debt 0).add $ (pressureAlias_flat B H.primitives (operators B) (base_bounds B) H.cumulative H.covariance $ 1 + sigma J).clm $ proj 0) $ (H.axisFlat $ 1 + sigma J).clm $ proj 0
      intro n z hz
      simp [radialMinusAlias, geometry, H.meanGood_eq_reduced_sub angularMode_ne_zero hz 0]
      rfl
    · exact H.mean.angular
    · exact H.mean.axial
  have hU := liftDomain_open standardStrip.isOpen_domain
  open WeightedJets Finset in
  have hsource : ChartJets 4 (liftDomain standardStrip.domain) id (fun m ↦ h * (1/2 + sigma J) - 2 * h * m)
      (fun n z ↦ (∑ l ∈ x.labels n, (source x l).oscillation n z) + x.state.errors.gaussian n z) := by
    let b l := addBlock (source x l)
      { x.blocks l with velocity n i := realCoefficients $ x.gaussian l n i, pressure := 0 }
    have hz l n z (hd : z ∈ geometry.domain) (ho : z ∉ labelCarrier l n) i j :
        (b l).velocity n i j z = 0 := by
      have hbroad := (ho $ refinedCarrier_subset_broad l n ·)
      have : realCoefficients (x.gaussian l n i) j z = 0 := by
        by_cases hj : j = 0
        · simp [hj, H.zeroGaussian]
        exact (H.inputSupport l).gaussian n i j hj z hd hbroad
      simp [b, HarmonicWaveInteraction.addBlock, this]
      exact congrFun (residualSource_zero_germ_on _ _ geometry.domain_open (refinedCarrier_closed l)
        (H.inputSupport l) j hd hbroad).eq_of_nhds i
    refine (window_sum (w := 1) (pi (f := fun l ↦ (b l.2).oscillation l.1) fun i ↦ ((sum (Icc (-(x.residualBand : ℤ)) x.residualBand) (by simp)
        fun j _ ↦ modulate_chart_jets ?_ $ show CarrierJets 4 (liftDomain standardStrip.domain) (2 * h) (fun l n z ↦ (b l).velocity n i j z.1)
            (fun l n z ↦ HarmonicFields.character j (phaseAngle (b l) n z)) by
          convert weightedCarrierJets hU
            (fun _ ↦ id) j fun l n z hz' ↦ (em _).imp (labelCarrier_phaseCell hGeom l n hz') fun hl ↦ eventually_of_mem (((geometry.domain_open.inter (labelCarrier_closed l n).isOpen_compl).preimage
              continuous_fst).mem_nhds ⟨geometry.strip_subset hz', hl⟩) fun y hy ↦ hz l n _ hy.1 hy.2 i j
          exact (ActualPrimaryCoherence.chartPhase_split ..).symm).clm Complex.reCLM).congr_germ
        fun ⟨n, l⟩ _ hn ↦ .of_forall fun z ↦ by
          unfold HarmonicBlock.oscillation HarmonicFields.field
          simp [evaluate_over (c := (b l).velocity n i) _ (HarmonicWaveInteraction.band_support_range ((H.sourceBand l).1 n i |>.add $
            band_realCoefficients $ H.bands.gaussian l n i)), phaseAngle, mul_comm])
        (fun _ ↦ hU.inter isOpen_const) (fun _ _ _ ↦ zero_le_one)
        x.labels _ (fun _ ↦ signedLabelOf_injective.injOn)
        (fun _ l _ ↦ l.1.val.property.1) _ _
        (physicalWindow_continuousOn · |>.comp continuous_fst.continuousOn fun _ ↦ And.left)
        (fun n l _ z hy hs ↦ labelCarrier_window hGeom l n hy.1 $
          oscillation_tsupport_carrier (hz l n) hy.1 $ subset_closure hs)).congr_values ?_
    · refine (native_of_class (.id ℝ _) (add ?_ $ ((H.gaussianFlat _ i j).conj_average $
          H.gaussianFlat _ i $ -j).congr_values fun _ _ ↦ (realCoefficients_apply ..).symm) one_half_pos
        fun _ _ _ ↦ (sqrt_eq_rpow _).le).precomp_linear meanProjection
      by_cases hj : j = 0
      · subst j
        simp [source, residualBlock_zero_mode]
        exact zero fun _ _ _ ↦ sqrt_nonneg _
      · exact mono_weight (H.residual i j hj)
          fun _ _ _ ↦ mul_le_of_le_one_right (sqrt_nonneg _) $ envelope_le_one ..
    · intro n z
      ext i
      simp [b, sum_add_distrib, H.representation.gaussian, HarmonicBlock.oscillation,
        HarmonicWaveInteraction.addBlock, field_realCoefficients]
      rfl
  have hf : SmOn f $ physicalSublevel h qbig := .sum fun k _ ↦ hs k
  have hq := originPast_q_tendsto_zero hpos hhalf
  have hq1 : ∀ᶠ w in originPast, 0 < physicalQ h w ∧ physicalQ h w ≤ 1 :=
    (originPast_before.and $ hq.eventually $ eventually_le_nhds one_pos).mono fun _ hw ↦ ⟨physicalQ_pos hpos hhalf hw.1, hw.2⟩
  have hlim := originPast_before.and $ hq.eventually_lt_const $ Q_pos M
  have hopen := physicalSublevel_open hpos hhalf $ Q M
  have hc := field_control (N := M) (g := residual (velocity f) (pressure ∘ f) - error certificate modulation upper B) hpos hhalf le_rfl
    (fun _ _ _ ↦ .rfl) le_rfl (r := (h * (1/2 + sigma J) - fixedLoss ·)) $ by
    simp only [fixedLoss, physicalLoss, ← sub_sub]
    let c := commonContext B
    let s := x.state
    let U := ActualWaveRegularityData.positiveDomain
    have hV := ActualWaveRegularityData.positiveDomain_open
    have hR : ∀ z ∈ U, z.1.radialCoord ≠ 0 := fun z hz ↦ hz.2.ne'
    let v n y i := baseComponents c n y i + incrementComponents s n y i
    let p n y := actualBasePressure B n y + s.totalPressureIncrement n y
    have hgraph n :
        let G := actualBandGraph n
        (∀ i, SmOn (v n · i) U) ∧ SmOn (p n) U ∧
          EqOn (fullResidual c s n)
            (graphResidual G.epsilon radius G.radial angularDirection G.axial G.temporal (v n) $ p n) U := by
      have hc i := (baseComponents_smooth certificate modulation upper B
        (index h) n i).mono positiveDomain_chart
      have hwave {a : Index B N0 → HarmonicFields.Coefficients MeanPoint}
          (ha : ∀ l, SmoothCoefficients geometry.domain $ a l) {f}
          (hf : ∀ z, f z = ∑ l ∈ x.labels n,
            (field (a l) ((x.blocks l).frequency n)
              ((x.blocks l).phase n) ((x.blocks l).angularFrequency n) z).re) : SmOn f U :=
        funext hf ▸ .sum fun l _ ↦ (Complex.reCLM.contDiff.comp_contDiffOn $
          field_smoothOn (fun j ↦ (ha l j).mono inter_subset_right)
            (phase_smooth_positive l n) _ _).mono
              fun _ h ↦ ⟨h.2, h.1⟩
      have hs i := ((tripleVector_smooth (H.primitives.mean.map (·.smooth)) n i).comp contDiffOn_fst fun _ ↦ And.left).add $
        hwave (H.coefficientSmooth · n i) (H.representation.velocity n · i)
      have hp0 := (pressureAtScale_smooth certificate modulation upper B $
        Q_pos n).mono fun z hz ↦ (positiveDomain_chart hz).2
      have hp := ((hP.smooth n).comp contDiffOn_fst
        $ fun _ ↦ And.left).add $ hwave
          (H.pressureCoefficientSmooth · n) $ H.representation.pressure n
      refine ⟨fun i ↦ (hc i).add $ hs i, hp0.add hp, fun z hz ↦ funext fun i ↦ context_fullResidual_eq_graph
        s hV hR hc hs hp0 hp hz ?_ i⟩
      intro j
      rw [State.errBase, hbase]
      exact fixed_base_residual certificate modulation upper B (index h) n (positiveDomain_chart hz) j
    refine polar_chart_jets (f := fun n ↦ fullResidual (commonContext B) x.state n - x.state.errors.base n) (by omega) (.restrict
        ((hsource.add $ ((hmean |>.mono_gain Q_le_one fun _ ↦ by nlinarith).add (native_of_class (.id ℝ _) (H.axisFlat _) zero_lt_one fun _ _ _ ↦ (rpow_one _).ge) |>.precomp_linear meanProjection).mono_gain Q_le_one fun k ↦ sub_le_self _ $ by positivity).congr_on (fun _ ↦ hU) ?_) (fun _ _ hz ↦ ⟨hz.1, hN.trans $ Nat.le_of_succ_le hz.2⟩) rfl rfl) .rfl ?_
      _ (rotationReadout_jets inner_pos vectorMap) ?_ fun n w ⟨hw, _, h3⟩ hn ha ↦
      (((eventually_and.1 $ eventually_of_mem ((activeExterior_open.inter
        $ physicalSublevel_open hpos hhalf _).mem_nhds ⟨⟨hw, ha⟩, hw, h3.trans_le $ by linarith [Q_antitone hn, Q_succ N]⟩)
        fun _ ⟨⟨h1, h2⟩, _, h3⟩ ↦ exterior_prefix he J h1 h3 h2).elim ResidualRegularity.residual_eventuallyEq).trans $ by
        filter_upwards [show stressForce certificate modulation upper B =ᶠ[𝓝 w] 0 by
          rcases not_and_or.1 ha with hl | hl
          all_goals simp at hl
          · exact stressForce_core_germ_of hpos hhalf _ (physicalProfile_zero_of_all _ _ _ ·) (stressZeroCore _ _) hw hl
          · exact stressForce_exterior_germ _ _ _ _ hw hl] with y hy
        simp [residual_identity, hy]).sub_eq
    · intro n z hz
      ext i
      have hreg : ExtractionRegular standardStrip.domain (commonContext B) x.state x.labels x.blocks x.gaussian 0 n :=
        ⟨⟨contDiffOn_fst.fst, fun _ hz ↦ (BaseContextAssembly.nativeStrip_radius hz).ne',
          contDiffOn_const.add $ (contDiffOn_const.mul $ (operators B).radialProfile.smooth n).smul contDiffOn_const,
          contDiffOn_const, contDiffOn_const⟩,
         tripleField_smooth (base_bounds B).smooth n,
         tripleField_smooth (GaugeDebtIncrement.smoothTriple_mono H.primitives.mean.regular.smooth
           geometry.strip_subset) n,
         (hP.smooth n).mono geometry.strip_subset,
         fun l _ ↦ ⟨H.phase l n, fun i ↦ .realCoefficients fun j ↦ (H.wave i j).smooth l n,
           .realCoefficients fun j ↦ (H.pressure j).smooth l n⟩,
         fun l _ k _ hlk ↦ disjoint_left.mpr fun y ⟨h, hs⟩ ⟨_, hs'⟩ ↦
          have G l hs := let hl := oscillation_tsupport_carrier (b := x.blocks l) (fun z hz hn i j ↦ by
              by_cases hj : j = 0
              · simp [hj, H.zeroVelocity l n i]
              · simpa [H.realVelocity l n i j z] using (H.inputSupport l).velocity n i j hj z hz
                  (hn $ refinedCarrier_subset_broad l n ·)) h hs
            And.intro (labelCarrier_window hGeom l n h hl) $ geometry_liftedSupport (ActualSignedGeometry.clock_outer_in_slot slots vectors_det outgoing.h_nonneg (ActualPrimaryBounds.label_large l) _) $ (clockWindow _).core_subset_outer $ sourceCell_subset_clock hl.choose_spec.2
          (slots.disjoint _ _ $ closedWindow_adjacency l.1.val.property.1 k.1.val.property.1 (hlk $ signedLabelOf_injective ·) (G l hs).1 (G k hs').1).notMem_of_mem_left
            (G l hs).2 (G k hs').2,
         fun l _ ↦ H.angular l n⟩
      simp [fullResidual, stateFullResidual_reconstructed standardStrip.isOpen_domain H.representation hreg hz, (stateGoodResidual_angularAverage standardStrip.isOpen_domain H.representation hreg hz i).symm.trans $ angularMean_fullGoodResidual H.meanHypotheses n hz i, ExcludedErrors.total, source, H.representation.alias_eq_lift]
      ring
    · intro n
      obtain ⟨hv, hp, he⟩ := hgraph n
      exact ((graphResidual_smooth
        hV _ contDiffOn_fst.fst.fst hR (ScaledGraph.radial_smooth _ hR)
        contDiffOn_const contDiffOn_const contDiffOn_const hv hp).congr he).sub (hbase ▸ contDiffOn_pi.mpr fun i ↦
        (errorAtScale_smooth certificate modulation upper B (Q_pos n) i).mono
          fun _ hz ↦ (positiveDomain_chart hz).2)
    · intro n w j hw hn hann hj hx
      replace hn := Nat.le_of_succ_le hn
      filter_upwards [preterminal_open.mem_nhds hw.1,
        (scaledRadial n).continuous.continuousAt $ (chartDomain_open inner j).mem_nhds hj,
        ((polarLift_smooth inner_pos j (annulus_axisFree inner_pos hann)).continuousAt.comp
            (commonLift_smoothAt h n $ annulus_axisFree inner_pos hann).continuousAt)
          (hV.mem_nhds hx)] with w hw hj hU
      let b := sqrt (Q n) * ActualPolarCoverage.inner
      let z := polarCoordinates b j w
      let G := actualBandGraph n
      have hb := mul_pos (sqrt_pos.mpr $ Q_pos n) inner_pos
      have hc := physical_chart_mem n hj
      have hvz := polarCoordinates_valid hb hc
      have hzgraph := commonGraph_polar n inner_pos j hj
      have hzU : z ∈ G.source U :=
        ⟨hvz.1, show G.map z ∈ U from hzgraph.symm ▸ hU⟩
      obtain ⟨hv, hp, he⟩ := hgraph n
      have hzback : cartesianCylinder z = w := polarCoordinates_back hb hc
      have hq := graph_q_eq hpos hhalf n hw ▸ hU.1.2.2
      have hw' : w ∈ physicalSublevel h qbig := ⟨hw, (div_lt_iff₀ $ Q_pos n).mp hq |>.trans_le $ by linarith [Q_antitone hn]⟩
      have hO := physicalSublevel_open hpos hhalf qbig
      have hwnear := hO.mem_nhds hw'
      have hlocal :
          (CyclePhysicalPrefixes.realize f ∘ cartesianCylinder) =ᶠ[𝓝 z] fun y ↦
            (frame (y.2 1) $ velocity G (v n) y, pressure G (p n) y) := by
        filter_upwards [cartesianCylinder_smooth.continuous.continuousAt $ hzback ▸ (cartesianChartDomain_open qbig n hb j).mem_nhds ⟨hw', hc, hzU⟩, (validCylindrical_open b j).mem_nhds hvz]
          with y hy hv
        exact (CyclePhysicalPrefixes.realized_prefix (cartesianChartDomain_open qbig n hb j)
          (fun k ↦ ((potential.contDiff.comp_contDiffOn $ hs k).mono
            fun _ ↦ .left).differentiableOn $ by simp) (d n hn b hb j) J hy).trans $ Prod.ext (polar_forward hb j _ hv) $ congrArg (pressure G _) $ polarCoordinates_forward hb j hv
      have herror : physicalPoint h (Q n) (map G z) = w :=
        (physicalPoint_commonGraph (Q_pos n) h _).trans hzback
      dsimp only [chartReadout]
      erw [rotationMap_chart inner_pos hj]
      apply physical_vector_of_components $ Q_pos n
      intro i
      have hu : ContDiffAt ℝ 2 (velocity f) (cartesianCylinder z) :=
        hzback ▸ ((smooth_velocity hO hf).contDiffAt hwnear).of_le (nat_le_infty 2)
      have hi := (congrFun (he hzU.2) i).trans $
        commonGraph_physical_residual (P := pressure ∘ f) (Q_pos n) h
          hV hR hv hp hzU hu
          (hzback ▸ ((pressure.contDiff.comp_contDiffOn hf).contDiffAt hwnear).diffAt : DfAt _ (cartesianCylinder z))
          (hlocal.fun_comp Prod.fst) (hlocal.fun_comp Prod.snd) i
      change _ = _ * frame (-(z.2 1)) (residual _ _ (cartesianCylinder z)) i at hi
      have hangle : z.2 1 = (chart inner j $ scaledRadial n w).2 :=
        congrArg Prod.snd hzgraph
      simp only [Pi.sub_apply, ← hzgraph, hbase]
      rw [hi, hzback]
      change _ - _ * frame (-(z.2 1)) (error certificate modulation upper B $ physicalPoint h (Q n) $ map G z) i = _
      simp [herror, hangle, mul_sub, residualDegree]
  exact (((error_jetRate certificate modulation B (by
      have hR := LeadingStressWeights.activeRight_pos nominal
      have hs : nominalHeatSwitch nominal ≤ activeRight nominal :=
        mul_le_mul_of_nonneg_left (exp_le_exp.2 $ by norm_num [HeatTailEdit.switchStart, tailEnd]) nominal.controls.radius_pos.le
      have ho := (nominalOuterX_lt_switch nominal).le.trans hs
      have h3 : nominalHeatSwitch nominal * exp 3 = activeRight nominal * exp (1/5 : ℝ) := by
        simp only [nominalHeatSwitch, OutgoingDilation.switchRadius_eq, activeRight, tailEnd, mul_assoc, ← exp_add]
        ring_nf
      simp only [nominalExteriorRadius, upper, max_le_iff]
      exact ⟨by linarith, by linarith [nominalOuterX_gt_radius nominal], by nlinarith [exp_bound_div_one_sub_of_interval (x := 1/5) (by norm_num) $ by norm_num]⟩) (isCompact_closedBall _ _)
    (nhdsWithin_le_nhds $ Metric.closedBall_mem_nhds _ zero_lt_one)
    originPast_before hq m $ le_max_left _ _).weaken hq1 $ le_max_right _ _).add
    (hc.rate hpos hhalf hlim (hq.eventually_le_const one_pos) m) hopen hlim
    ((error_smooth certificate modulation upper B).mono fun _ hw ↦ ⟨hw.1, trivial⟩)
    hc.smooth |>.congr_on hopen hlim fun w _ ↦ add_sub_cancel _ _).weaken hq1 $ by unfold gain sigma; linarith
end ActualCycleResidualBounds

-- === NavierStokes.ActualCurrentCarrierJets ===
namespace ActualCurrentCarrierJets
open ActualPrimaryBounds ActualParticularStageControls
theorem actualCarrier_character {x : ActualCycleState B N0} l j n :
    carrier ((data x l j).background.frequency n)
      ((data x l j).background.phase n) =
        character (j : ℝ) ∘ weightedPhase l n :=
  data_phase l j ▸ funext fun _ ↦ character_eq_of_mul_eq $ mul_assoc ..

theorem primaryCarrier_character (l : SignedLabel B N0) n z :
    carrier ((signedCoefficients l).frequency n) ((signedCoefficients l).phase n) z =
      character ((1 : ℤ) : ℝ) (weightedPhase l n z) :=
  character_eq_of_mul_eq $ by simp [weightedPhase]

end ActualCurrentCarrierJets

-- === NavierStokes.ActualCurrentWaveSupport ===
namespace ActualCurrentWaveSupport
open ActualParticularCoherence PhysicalMeanJetBounds ValidDyadicBandCover ActualPolarCoverage ActualPrimary
abbrev Index B N0 := ActualInitialization.Index B N0
variable {B N0 : ℕ}
theorem nativePoint_parameterDomain n (hw : w ∈ band h n) :
    (nativePoint n w).1.slowPair ∈ standardRegion.carrier :=
  selected_mean_domain n hw.1 hw.2.2 $ by grind [band]

/-- A label contributes only on its refined carrier, on each band. -/
abbrev ModeSupport {E} [Zero E] (l : Index B N0) (f : ℕ → SpaceTime → E) :=
  ∀ n w, w ∈ band h n → graph h n w ∉ refinedCarrier l n → f n w = 0

section
variable {E : Type*} [Zero E] {l : Index B N0} {f : ℕ → SpaceTime → E} {n w} (hs : ModeSupport l f) (hw : w ∈ band h n)
include hs hw
theorem ModeSupport.exterior 
    (ho : w ∉ active) : f n w = 0 :=
  hs n w hw fun hc ↦ ho $ (profileRadius_mem_iff_active hw.1).mp $
    graph_profileRadius_eq outgoing.h_pos outgoing.h_lt_half n hw.1 ▸
      ((mem_refinedCarrier_iff l n (nativePoint_parameterDomain n hw).1).mp hc).2.1

theorem ModeSupport.zero_germ (ho : w ∉ active) : f n =ᶠ[𝓝 w] 0 := by
  filter_upwards [(band_open outgoing.h_pos outgoing.h_lt_half n).mem_nhds hw,
    activeExterior_open.mem_nhds ⟨hw.1, ho⟩] with y hy he
  exact hs.exterior hy he.2
end

variable (hN : geometricThreshold ≤ N0) (x : ActualCycleState B N0) (l : Index B N0) (hs : InputSupportOn geometry.domain (refinedCarrier l) (x.blocks l) (x.gaussian l) 0) (j)
include hN hs
open ActualParticularStageControls ActualWaveRegularityData AxisymmetricResidual PeriodizedWaveBounds.CopyData in
theorem current_mode_support : ModeSupport l (localMode x l j) := fun n w hw hn ↦
  have h := off_carrier_germs x hN l hs j n (z := nativePoint n w) (nativePoint_parameterDomain n hw) hn
  (wave_zero_at (copyData x l j).common
    ActualPrimaryBounds.fullStrip (directions B) h.1.eq_of_nhds h.2.2.1.eq_of_nhds).elim fun _ _ ↦ by simp_all [physicalMode, realVector, pack, copyPressure, copyPotential, common]
end ActualCurrentWaveSupport

namespace ActualCurrentParticularPhysical
open ChartScales CorrectionInitialization.ActualPrimary

theorem physicalMode_eq_of_transport {n m w} {f f'} {g g'}
    (ha : f (nativePoint n w) = ratioPower (Q n) (Q m) h • f' (nativePoint m w))
    (hp : g (nativePoint n w) = pressureWeight h (Q n) (Q m) • g' (nativePoint m w)) :
    physicalMode n f g w = physicalMode m f' g' w := by
  simp [physicalMode, ha, hp, smul_smul, ← mul_assoc, pressureWeight, (mul_comm _ _).trans (ratioPower_cancel (Q_pos n) (Q_pos m) _)]
end ActualCurrentParticularPhysical

-- === NavierStokes.CurrentParticularLabelBounds ===
open ActualCurrentWaveSupport
namespace CurrentParticularLabelBounds
open CorrectionInitialization.ActualPrimary ChartScales SquaredPartition PhysicalWaveSum CoordinateAlgebra ValidDyadicBandCover PhysicalMeanJetBounds ActualPrimaryCovariance
variable {w : SpaceTime} {B N0 : ℕ}
abbrev Label B N0 := ActualCurrentParticularPhysical.Label B N0
section
variable (w)
abbrev windowPosition := (physicalPoint h w).1
def window :=
  (logCoordinate $ physicalQ h w, windowPosition w)
end
theorem refinedCarrier_window (hN : geometricThreshold ≤ N0)
    {l : Label B N0} {n} (hw : w ∈ band h n)
    (hs : PhysicalMeanJetBounds.graph h n w ∈ refinedCarrier l n) :
    window w ∈ closedWindow (D h) (signedLabelOf l) := by
  have hb := refinedCarrier_subset_broad l n hs
  refine ⟨Ioo_subset_Icc_self ?_, ?_⟩
  · have := labelCarrier_log_band hN (graph_time_pos h n hw.1) hb
    rwa [physicalScale, graph_q_eq outgoing.h_pos outgoing.h_lt_half n hw.1, mul_div_cancel₀ _ (Q_pos n).ne'] at this
  · convert nativeSlowCore_physicalBox l $ labelCarrier_slow_core l n hb
    rw [nativePoint_position, graph_eq_meanChart]
    exact (congrArg Prod.fst $ (toAbsolute n).apply_symm_apply (physicalPoint h w)).symm
end CurrentParticularLabelBounds

-- === NavierStokes.ActualValidBandWaves ===
namespace ActualValidBandWaves
open CorrectionInitialization.ActualPrimary ActualInitialCoherence ValidDyadicBandCover Finset ActualSignedCoherence CyclePhysicalPrefixes SolenoidalDiagonal PhysicalMeanJetBounds ActualCyclePreservation
variable {B N0} {w : SpaceTime}

section
variable {E J : Type*} [AddCommMonoid E]
abbrev bandSum modes
    (f : ActualInitialization.Index B N0 → J → ℕ → SpaceTime → E) n w :=
  ∑ l ∈ activeLabels standardRegion B N0 n, ∑ j ∈ modes, f l j n w

/-- A band can omit a label only when its contribution vanishes there. -/
theorem compatible_modes {N}
    modes
    {f : ActualInitialization.Index B N0 → J → ℕ → SpaceTime → E}
    (agree : ∀ n m k w, index h n + k = index h m →
      w ∈ band h n → w ∈ band h m →
      ∀ l j, j ∈ modes → f l j n w = f l j m w)
    (zero_off : ∀ l j, j ∈ modes → ModeSupport l (f l j)) :
    Compatible h N (bandSum modes f) := fun n m w hw ↦
  have he l :=
    (le_total ..).elim
      (fun hle ↦ sum_congr rfl $ agree n m _ w (add_tsub_cancel_of_le hle) hw.1 hw.2 l)
      fun hle ↦ .symm $ sum_congr rfl $ agree m n _ w (add_tsub_cancel_of_le hle) hw.2 hw.1 l
  have hz n hn l hln :=
    sum_eq_zero fun j hj ↦ zero_off l j hj n w hn $
      mt (core_active l n $ nativePoint_parameterDomain n hn) hln
  sum_congr_of_eq_on_inter (fun l _ h ↦ (he l).trans $ hz m hw.2 l h)
    (fun l _ h ↦ (he l).symm.trans $ hz n hw.1 l h) fun l _ _ ↦ he l

end

theorem realize_glued_modes {J : Type} {V} [AddCommMonoid V] [Module ℝ V] {N n}
    {modes} {f}
    (hc : Compatible h N (bandSum modes f)) (hn : N ≤ n) (hw : w ∈ band h n)
    (hs : ∀ l j, j ∈ modes → SmAt (f l j n) w)
    (R : V →ₗ[ℝ] Space × ℝ) (v : ActualInitialization.Index B N0 → J → V)
    (hv : ∀ l j, j ∈ modes → realizeWave (f l j n) w = R (v l j)) :
    realizeWave (field h N (bandSum modes f)) w =
      R (∑ l ∈ activeLabels standardRegion B N0 n, ∑ j ∈ modes, v l j) := by
  simpa [sum_product, realizeWave, spatialCurl_eq_of_eventuallyEq ((field_germ hpos hhalf hc hn hw).fun_comp _), field_eq hc hn hw] using (show realizeWave (fun w ↦ ∑ k ∈ _ ×ˢ modes, f k.1 k.2 n w) w = ∑ k ∈ _ ×ˢ modes, realizeWave (f k.1 k.2 n) w from
    Prod.ext (by simpa [Prod.fst_sum, comp_def] using spatialCurl_finset_sum _ _ fun k hk ↦ differentiableAt_fst.comp w (hs _ _ (mem_product.mp hk).2).diffAt) $ by simp [Prod.snd_sum]).trans
    $ sum_congr rfl fun k hk ↦ hv _ _ (mem_product.mp hk).2

variable {n m k} (hi : index h n + k = index h m)
include hi
theorem nativePoint_bandMap :
    chart n m k (nativePoint n w) = nativePoint m w :=
  Prod.ext (by simp only [nativePoint, graph_eq_meanChart]; exact bandChart_chart n m k hi _) rfl

theorem nativePoint_overlap 
    (hn : w ∈ band h n) (hm : w ∈ band h m) :
    (nativePoint n w).1.slowPair ∈ overlap n m :=
  ⟨nativePoint_parameterDomain n hn, show (chart n m k (nativePoint n w)).1.slowPair ∈ _ from nativePoint_bandMap hi ▸ nativePoint_parameterDomain m hm⟩

end ActualValidBandWaves

-- === NavierStokes.ActualCurrentParticularBounds ===
open ActualWaveRegularityData
namespace ActualCurrentParticularBounds
open ActualPrimary PhysicalResidualJetBounds ActualPolarCoverage ChartScales PeriodizedWaveBounds Complex PhysicalMeanJetBounds CoordinateAlgebra WeightedJets ActualCycleResidualBounds

open CurrentPhysicalChartJets
theorem common_potential_or_zero {E I} [NormedAddCommGroup E] [NormedSpace ℝ E] (a : CopyData E I) (K : Cells E I)
    (hcut : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i)
    s d {n x} {P : I → Prop}
    (hcover : ∀ i, x ∈ K.carrier n i → P i ∨
      ((a.localized i).amplitude n =ᶠ[𝓝 x] 0) ∧ ((a.localized i).pressure n =ᶠ[𝓝 x] 0)) :
    (∃ i, P i) ∨ (a.common.potentialAmplitude s d n =ᶠ[𝓝 x] 0) ∧
      (a.common.pressure n =ᶠ[𝓝 x] 0) := by
  rcases a.common_cover K hcut with ⟨i, hi, ha, hp⟩ | ⟨_, ha, hp⟩
  · exact (hcover i hi).imp (⟨i, ·⟩) fun ⟨hu, hq⟩ ↦
      ⟨(ha.trans hu).mono fun _ ↦ a.common.potentialAmplitude_zero s d n, hp.trans hq⟩
  · exact .inr ⟨ha.mono fun _ ↦ a.common.potentialAmplitude_zero s d n, hp⟩
variable {N0 B}
abbrev Label B N0 := ActualParticularStageControls.Label B N0
open ActualPrimaryBounds (fullStrip)
abbrev weightFull (l : Label B N0) := ActualPrimaryBounds.fullEnvelope l
/-- Pressure has the larger physical scaling loss, so it bounds both wave components. -/
abbrev modeLoss m := 2 * h * m + loss (2 * CoordinateAlgebra.A h) m

abbrev physicalBandContext := ValidDyadicBandCover.jetContext h 4

abbrev PhysicalModeJets {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Label B N0 → ℕ → SpaceTime → V) r :=
  (physicalBandContext.reindex (Prod.fst : ℕ × Label B N0 → ℕ)).GainJets r (fun i ↦ f i.2 i.1)

/-- A mode's phase estimate controls both coefficients, before their different physical readouts. -/
theorem physical_mode_bounds
    {a : Label B N0 → ℕ → WavePoint → ComplexVector} {b : Label B N0 → ℕ → WavePoint → ℂ}
    {K : Label B N0 → ℕ → ℝ} {Φ : Label B N0 → ℕ → WavePoint → ℝ}
    {α} (j : ℤ)
    (ha : UniformWaveClass fullStrip weightFull α a)
    (hb : UniformWaveClass fullStrip weightFull α b)
    (hzero : ∀ l n z, z ∈ fullStrip.domain →
      (∃ k, z ∈ ActualPrimaryBounds.phaseCell n (l, k)) ∨
      (a l n =ᶠ[𝓝 z] 0) ∧ (b l n =ᶠ[𝓝 z] 0))
    (hphase : ∀ l n z, carrier (K l n) (Φ l n) z = character (j : ℝ) (weightedPhase l n z)) :
    let f l n := vectorMode (K l n) (Φ l n) (a l n)
    let g l n := mode (K l n) (Φ l n) (b l n)
    (∀ l n, SmOn (f l n) nativeDomain ∧ SmOn (g l n) nativeDomain) →
    (∀ l n, ModePeriodic (f l n) (g l n)) →
    (∀ l, ModeSupport l fun n ↦ physicalMode n (f l n) (g l n)) →
    PhysicalModeJets (fun l n ↦ physicalMode n (f l n) (g l n))
      (fun m ↦ h * α - modeLoss m) := by
  intro f g hs hp hann
  simp only [← sub_sub]
  refine polar_chart_jets le_rfl ((modulate_chart_jets
    (native_of_class meanProjection (ha.prodMk hb) one_half_pos fun i z _ ↦
      (mul_le_of_le_one_right (sqrt_nonneg _) (ActualPrimaryBounds.fullEnvelope_le_one i.2 i.1 z)).trans_eq $ sqrt_eq_rpow _)
    (weightedCarrierJets fullStrip.isOpen_domain .rfl j fun l n z hz ↦
      (hzero l n z hz).imp_right fun ⟨h1, h2⟩ ↦ h1.prodMk h2)).congr_values
    fun i z ↦ by
      ext
      all_goals simp [← hphase, f, g, vectorMode, mode, mul_comm]) Subset.rfl
    (fun i ↦ (hs i.2 i.1).elim fun a b ↦ (a.prodMk b).mono inter_subset_left)
    -- Use the pressure scaling for the pair, absorbing the smaller potential scaling in the readout.
    (fun n y ↦ ContinuousLinearMap.prodMapL ℝ ComplexVector Space ℂ ℝ
      (Q n ^ (2 * A h - h) • potentialReadout y, reCLM))
    ((((const_uniform _ fun n ↦ by
        rw [norm_of_nonneg (rpow_nonneg (Q_pos n).le _)]
        exact rpow_le_one (Q_pos n).le (Q_le_one n) (by unfold A; linarith [outgoing.h_pos])).smul_unit
      (rotationReadout_jets inner_pos realVectorCLM)).prodMk (const_fixed reCLM)).clm _)
    ?_ fun i _ hw _ ↦ (hann i.2).zero_germ hw
  rintro ⟨n,l⟩ w i _ _ _ hi _
  filter_upwards [eventually_chartDomain i n hi] with y hy
  have hq := sqrt_pos_of_pos $ Q_pos n
  have hX := mul_pos hq inner_pos
  simp [physicalMode, nativePoint_chart_eq (hp l n).1 hX i $ physical_chart_mem n hy,
    nativePoint_chart_eq (hp l n).2 hX i $ physical_chart_mem n hy, commonGraph_polar n inner_pos i hy, chartReadout, ← realVectorCLM_apply, smul_smul, ← rpow_add $ Q_pos n, radialProjection_eq_sqrt_smul n,
    rotationMap_smul hq]
  congr 2
  ring

end ActualCurrentParticularBounds

namespace ActualValidBandWaves
open ActualMeanPotentialRealization CyclePhysicalPrefixes ChartScales ActualPrimaryBounds CorrectionInitialization.ActualPrimary ActualPrimaryCoherence ActualCycleResidualBounds ActualParticularPotentialCoherence

abbrev blockFields (n : ℕ) (b : HarmonicBlock MeanPoint) :
    NativeFields :=
  (b.oscillation n, b.oscillatoryPressure n)

open CurlClassBounds
variable {B N0} (l : ActualInitialization.Index B N0)
abbrev primaryPotential n
    (a : WavePoint → ComplexVector) :=
  let e := signedCoefficients l
  let d := directions B
  vectorPotential (e.frequency n) (e.radius n) (d.radialField n) (fun _ ↦ d.angular)
    (d.axialField fullStrip n) (e.phase n) a

abbrev primaryFields n
    a p :=
  let e := signedCoefficients l
  (primaryPotential l n a, mode (e.frequency n) (e.phase n) p)

abbrev primaryBandMode n
    a p :=
  physicalMode n (primaryFields l n a p).1 (primaryFields l n a p).2

abbrev OffCarrierZero (n : ℕ)
    (a : WavePoint → ComplexVector) (p : WavePoint → ℂ) : Prop :=
  ∀ z ∈ nativeDomain, z.1 ∉ refinedCarrier l n →
    a z = 0 ∧ p z = 0

theorem primary_support {B N0} (l : ActualInitialization.Index B N0)
    {a : ℕ → WavePoint → ComplexVector} {p : ℕ → WavePoint → ℂ}
    (hz : ∀ n, OffCarrierZero l n (a n) (p n)) :
    ModeSupport l (fun n ↦ primaryBandMode l n (a n) (p n)) := fun n _ hw ho ↦
  ((hz n _ (nativePoint_parameterDomain n hw) ho).elim $ wave_zero_at { signedCoefficients l with amplitude := a, pressure := p } fullStrip (directions B)).elim fun (_ : primaryPotential l n (a n) _ = 0) _ ↦ by simp_all [physicalMode, ← CurrentPhysicalChartJets.realVectorCLM_apply]

open ActualSignedCoherence (chart carrier_transport carrier_phaseWeight normal_transport)

theorem primary_mode_eq_ordered {n m k w}
    (hi : index h n + k = index h m)
    {a b} {p q} :
    let x := nativePoint n w
    let y := chart n m k x
    a x = velocityWeight h (Q n) (Q m) • b y →
    p x = pressureWeight h (Q n) (Q m) • q y →
    primaryBandMode l n a p w = primaryBandMode l m b q w := by
  intro x y ha hp
  have hy : chart n m k x = nativePoint m w := nativePoint_bandMap hi
  have hphase := carrier_transport l n m k hi x
  apply physicalMode_eq_of_transport
  · rw [← potential_weight (Q_pos n) $ Q_pos m]
    simpa only [hy] using! vectorPotential_scale_of_products (carrier_phaseWeight n m) hphase
      (normal_transport l n m k hi x) ha
  · simpa only [hy] using! mode_scale_of_products hphase hp

theorem primary_native_smooth n
    {a} {p}
    (ha : SmOn a positiveDomain) (hp : SmOn p positiveDomain) (hz : OffCarrierZero l n a p) :
    SmOn (primaryFields l n a p).1 nativeDomain ∧ SmOn (primaryFields l n a p).2 nativeDomain :=
  have h := positive_phase l n
  full_wave_smooth
    (contDiffOn_pi' (contDiffOn_mode _ h $ contDiffOn_pi.mp ((normalCoefficient_contDiffOn positiveDomain_open (phaseNormal_contDiffOn (positive_geometry l n) positiveDomain_open h) ha fun _ hx ↦ piece_normal_ne _ _ _ _ $ positiveDomain_chart hx).const_smul $ inverseCarrier _) ·))
    (contDiffOn_mode _ h hp) fun z hd hr ↦ (hz z hd fun hc ↦ hr $
    ((mem_refinedCarrier_iff l n $ standardRegion.time_pos _ hd).mp hc).2.1).elim $ wave_zero_at { signedCoefficients l with amplitude := fun _ ↦ a, pressure := fun _ ↦ p } fullStrip (directions B)

open CopyAngularInvariance in
/-- The initial and signed modes have the same phase and cylindrical frame. -/
theorem primary_periods (l : ActualInitialization.Index B N0) n
    {a} {p}
    (ha : Invariant ((0 : MeanPoint), 1) a)
    (hp : Invariant ((0 : MeanPoint), 1) p) :
    ModePeriodic (primaryFields l n a p).1 (primaryFields l n a p).2 :=
  have hf := mul_div_cancel₀ _ (chartCoefficients_frequency_pos ..).ne'
  have hA := chartCoefficients_angular ..
  have hphi := phase_angular_affine l n
  ⟨vectorPotential_fullTurn hA.radius hA.radial_field (.const _) (.const _) hphi ha hf, mode_fullTurn hphi hp hf⟩

variable {n a i w}
theorem native_positive_on_chart
    (ha : 0 < a) (hw : w ∈ cartesianDomain a i) (hb : w ∈ ValidDyadicBandCover.band h n) :
    (actualBandGraph n).map (polarCoordinates a i w) ∈ positiveDomain :=
  ⟨by rw [actualBandGraph, wavePoint_eq_graph ha h n hw]; exact nativePoint_parameterDomain n hb,
    mul_pos (rpow_pos_of_pos (Q_pos n) _) (polarCoordinates_valid ha hw).1⟩

/-- Read the curl and pressure of one mode on the physical chart. -/
theorem mode_readout {f} {g}
    (ha : 0 < a) (hw : w ∈ cartesianDomain a i) (hb : w ∈ ValidDyadicBandCover.band h n)
    (periodic : ModePeriodic f g) v :
    let z := polarCoordinates a i w
    let G := actualBandGraph n
    SmOn f nativeDomain →
    (∀ k, (cylindricalCurl ScaledGraph.radius G.radial HarmonicResidual.angularDirection G.axial
      f (G.map z) k).re = v.1 (ScaledGraph.map G z) k) →
    (g (G.map z)).re = v.2 (G.map z) →
    realizeWave (physicalMode n f g) w =
      chartReadout a i G w v := by
  intro z G hs hc hp
  refine Prod.ext (chart_curl_eq i fun k ↦ ?_) ?_
  · have H := physicalPotentialMode_curl periodic.1 ha i (polarCoordinates_valid ha hw)
      (hs.contDiffAt_open nativeDomain_open $ (native_positive_on_chart ha hw hb).1) k
    dsimp only at H
    rwa [polarCoordinates_back ha hw, hc k] at H
  · show _ * _ = pressureMap _ v.2 z
    rw [pressureMap_commonGraph $ Q_pos n, nativePoint_chart_eq periodic.2 ha i hw, hp]

theorem primary_mode_readout {B N0} (l : ActualInitialization.Index B N0) {n a i w}
    {u} {p}
    (ha : 0 < a) (hw : w ∈ cartesianDomain a i) (hb : w ∈ ValidDyadicBandCover.band h n)
    (hu : SmOn u positiveDomain)
    (ht : ∀ y ∈ positiveDomain, normalDot
      ((signedCoefficients l).normal fullStrip
        (directions B) n y) (u y) = 0) :
    let e := signedCoefficients l
    let d := directions B
    let F := primaryFields l n u p
    let G := commonGraph (Q n) h (index h n)
    let v := vectorMode (e.frequency n) (e.phase n)
      (realizedCoefficient (e.frequency n) (e.radius n) (d.radialField n) (fun _ ↦ d.angular)
        (d.axialField fullStrip n) (e.phase n) u)
    SmOn F.1 nativeDomain → ModePeriodic F.1 F.2 →
    realizeWave (physicalMode n F.1 F.2) w =
      chartReadout a i G w (fun x k ↦ (v x k).re, fun x ↦ (mode (e.frequency n) (e.phase n) p x).re) :=
  fun hs H ↦ mode_readout ha hw hb H _ hs (fun k ↦ by
    rw [← chart_radial B n, ← chart_axial B n standardRegion]
    have := native_positive_on_chart ha hw hb
    exact congrArg _ $ congrFun (cylindricalCurl_vectorPotential_of_differentiable (chartCoefficients_frequency_pos ..).ne'
      ((positive_phase l n).contDiffAt_open positiveDomain_open this).diffAt
      (differentiableAt_pi.1 ((normalCoefficient_contDiffOn positiveDomain_open (phaseNormal_contDiffOn (positive_geometry l n) positiveDomain_open $ positive_phase l n) hu fun _ hy ↦ piece_normal_ne standardRegion _ _ n $ positiveDomain_chart hy).contDiffAt_open positiveDomain_open this).diffAt)
      (piece_normal_ne standardRegion _ _ n $ positiveDomain_chart this) $ ht _ this) k) rfl
end ActualValidBandWaves

-- === NavierStokes.GluedStageEstimates ===
namespace GluedStageEstimates
open CorrectionInitialization.ActualPrimary ActualCyclePreservation ChartScales
theorem mean_gain j : gain h (j + 1) ≤ h * (1 + sigma j - 2 * kappa) := by
  simp [gain, sigma]
  nlinarith [outgoing.h_nonneg, kappa_small]

theorem wave_gain j : gain h (j + 1) ≤ h * (1 + sigma j - kappa) := by
  simp [gain, sigma]
  nlinarith [outgoing.h_nonneg, kappa_small]

theorem gain_le_current_exponent j : gain h (j + 1) ≤ h * (1 / 2 + sigma j + 1 / 2) := by
  simp [gain, sigma]
  nlinarith [outgoing.h_nonneg, kappa_small]
end GluedStageEstimates

end NavierStokes
end

noncomputable section
namespace NavierStokes.InitialBandFields
/- The startup potential and pressure use the cut primary coefficients on each dyadic band. -/
open Set Filter
open CorrectionInitialization.ActualPrimary (h standardRegion chartCutoff)
open ActualPrimaryBounds (cutCoefficients fullStrip directions)
open ActualPrimaryCoherence (chart_cutoff_smooth chart_amplitude_smooth chart_cutPressure_smooth piece_tangent toAbsolute_bandChart)
open ChartScales (Q Q_pos)
open CorrectionInitialization.CommonWindow (index)

section
open ActualPrimaryBounds LabelSumBounds
variable {B N0}
abbrev potentialCoefficient (l : SignedLabel B N0) :=
  (cutCoefficients l).potentialAmplitude fullStrip (directions B)
theorem potentialCoefficient_uniform :
    UniformWaveClass fullStrip (fullEnvelope (B := B) (N0 := N0)) 1 potentialCoefficient := by
  have hs := actual_local_inputs.potentialAmplitude_class
    (normalFloor_pos B N0) (fun _ _ _ _ hi ↦ actualFamily_normal_lower hi) inverse_carrier_local
  rw [add_halves] at hs
  exact uniform_of_control_local hs
    (fun l n _ ha _ ↦ ha.mono fun _ ↦ (cutCoefficients l).potentialAmplitude_zero fullStrip _ n)
end

abbrev Label := ActualInitialization.Index
variable {B N0 : ℕ} (l : Label B N0) (n : ℕ)

abbrev cut (l : Label B N0) := cutCoefficients l
abbrev nativePair := ActualValidBandWaves.primaryFields l n
  ((cut l).amplitude n) ((cut l).pressure n)

theorem cut_amplitude_smooth :
    SmOn ((cutCoefficients l).amplitude n) ActualWaveRegularityData.positiveDomain :=
  (chart_cutoff_smooth ..).contDiffOn.smul $
    (chart_amplitude_smooth _ _ n).mono $ positiveDomain_chart.trans inter_subset_right

open ActualCurrentParticularPhysical (ModePeriodic) in
theorem periods : ModePeriodic (nativePair l n).1 (nativePair l n).2 :=
  let H := CorrectionInitialization.ActualPrimary.chartCoefficients_angular l.2 l.1 n
  ActualValidBandWaves.primary_periods l n
    (H.cutoff.map₂ H.amplitude (· • ·)) $ H.cutoff.map₂ H.pressure (· • ·)

open ValidDyadicBandCover (band)

open ActualCoreSupport ActualValidBandWaves in
theorem off_carrier : OffCarrierZero l n ((cut l).amplitude n) ((cut l).pressure n) :=
  fun _ hz ho ↦ let ht := standardRegion.time_pos _ hz
    ⟨not_ne_iff.mp (ho ∘ cut_amplitude_mem_refined l n ht),
      not_ne_iff.mp (ho ∘ cut_pressure_mem_refined l n ht)⟩

open ActualCurrentParticularPhysical ActualValidBandWaves in
theorem native_smooth :
    SmOn (nativePair l n).1 nativeDomain ∧ SmOn (nativePair l n).2 nativeDomain :=
  primary_native_smooth l n (cut_amplitude_smooth l n)
    ((chart_cutPressure_smooth _ _ n).mono fun _ hx ↦ (positiveDomain_chart hx).2) $ off_carrier l n

abbrev localMode := ActualValidBandWaves.primaryBandMode l n ((cut l).amplitude n) ((cut l).pressure n)

theorem mode_support : ActualCurrentWaveSupport.ModeSupport l (localMode l) :=
  ActualValidBandWaves.primary_support l $ off_carrier l

omit l n in
open ActualSignedCoherence (chart) in
open CorrectionInitialization.ActualPrimary (toAbsolute) in
open PhysicalParticularWave (ratioPower ratioPower_rescale) in
theorem mode_eq_ordered (l : Label B N0) {n m k w} (hi : index h n + k = index h m) :
    localMode l n w = localMode l m w := by
  let x := ActualCurrentParticularPhysical.nativePoint n w
  let y := chart n m k x
  have scale {V : Type} [MulAction ℝ V] a (f : MeanPoint → V) :
      chartCutoff l.2 l.1 n x • (Q n ^ a • f (toAbsolute n x.1)) =
      ratioPower (Q n) (Q m) a • (chartCutoff l.2 l.1 m y • (Q m ^ a • f (toAbsolute m y.1))) := by
    unfold chartCutoff
    erw [toAbsolute_bandChart hi x.1, smul_comm $ ratioPower .., smul_smul $ ratioPower ..,
      ratioPower_rescale $ Q_pos m]
  exact ActualValidBandWaves.primary_mode_eq_ordered l hi (scale (CoordinateAlgebra.A h) _) $ scale (2 * CoordinateAlgebra.A h) _

open ActualCurrentParticularBounds
open ActualPrimaryBounds ActualCurrentCarrierJets in
theorem mode_bounds {B N0} :
    PhysicalModeJets (fun (l : Label B N0) ↦ localMode l)
      (fun m ↦ h - modeLoss m) := by
  simpa using! physical_mode_bounds 1 potentialCoefficient_uniform chart_cut_pressure_uniform
    (fun l n _ hz ↦ (actual_input_cover l n hz).imp (·.imp fun _ ↦ And.left)
      (And.imp_left (·.mono fun _ ↦ (cutCoefficients l).potentialAmplitude_zero fullStrip _ n)))
    primaryCarrier_character native_smooth periods mode_support

open ActualInitialization ActualValidBandWaves CyclePhysicalPrefixes
theorem mode_on_chart {w} {a} (ha : 0 < a) i
    (hb : w ∈ band h n) (hw : w ∈ cartesianDomain a i) :
    realizeWave (localMode l n) w =
      chartReadout a i (PhysicalResidualBridge.commonGraph (Q n) h (index h n)) w (blockFields n (primaryBlock l)) := by
  simp only [blockFields, primaryBlock_represents]
  exact primary_mode_readout l ha hw hb (cut_amplitude_smooth l n)
    (fun _ hy ↦ piece_tangent _ _ _ _ (positiveDomain_chart hy).2)
    (native_smooth l n).1 $ periods l n

theorem sum_native B N0 n :
    let x := initialCycleState B N0
    (∑ l ∈ CorrectionInitialization.ActualPrimary.activeLabels standardRegion B N0 n, blockFields n (primaryBlock l)) =
      (x.state.oscillation n, x.state.oscillatoryPressure n) := by
  have HR := (initial_invariant_on B N0 ActualCoreSupport.initial_inputSupport).representation
  ext z i <;> simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, blockFields,
    HR.velocity, HR.pressure, initialCycleState_blocks]

end NavierStokes.InitialBandFields

namespace NavierStokes.ActualPhysicalStageBounds
open Filter Set SpatialCurl ChartScales PhysicalWaveSum DiagonalResidual CorrectionInitialization.ActualPrimary ActualMeanPhysicalData FinalSlowBase InitializedPhysicalBackground TailGaugePotential CutStageEstimates CoordinateAlgebra StageBundle Prod
variable {qbig} (B N0 N) (hN : 4 ≤ N) (hq : qbig ≤ Q N)
include hN hq
open ActualCurrentParticularBounds
abbrev initialLoss (m : ℕ) :=
  max (A h + 2 * ((m : ℝ) + 1)) $ max (modeLoss $ m + 1) $ modeLoss m

abbrev initialMeanStage B N0 N :=
  pack (initialStream B N0 N) (initialAngular B N0 N) $ initialPressure B N0 N

omit hN hq in
theorem initial_rate {F}
    (Hcorr : FieldControl h qbig (wave ∘ F + initialMeanStage B N0 N) (-modeLoss ·))
    (hqbig : 0 < qbig) {l : Filter SpaceTime} (hl : l ≤ endpoint)
    (hbox : ∀ᶠ w in l, (SlowBorelBase.cartesianChart h w).2.1 ≤ boxRadius nominal upper) m :
    JetRate l (physicalQ h)
      (fun w ↦ spatialCurl (finalPotential certificate modulation upper B +
        (fst ∘ F + initialStream B N0 N)) w +
        initialAngular B N0 N w) m (-initialLoss m) := open BaseResidual Metric AxisymmetricFields AnnularEndpoint in by
  have hh := outgoing.h_pos
  have hh1 := outgoing.h_lt_half
  have hU := physicalSublevel_open hh hh1 qbig
  have hlU := (endpoint_sublevel hh hh1 hqbig).filter_mono hl
  have hq1 := (endpoint_q_small hh hh1).filter_mono hl
  have hcorr := Hcorr.velocity hU (R := (-initialLoss ·)) (by simp) $ by simp
  have S : PhysicalApproach l h 0 _ :=
    ⟨closedBall _ 1, isCompact_closedBall _ _, hl $ nhdsWithin_le_nhds $ closedBall_mem_nhds _ zero_lt_one,
      endpoint_past.filter_mono hl, by
      filter_upwards [hq1, hbox] with z hz hR
      exact ⟨div_nonneg (radialEnergy_nonneg _) hz.1.le, hR⟩,
      (physicalQ_tendsto_zero hh hh1 rfl).mono_left hl⟩
  have hd := coefficients_smooth certificate modulation
  have e0 := prefixVelocity_smooth hh hh1 hd m nominal.norm
  have hv := (velocity_smooth certificate modulation upper B).sub e0
  refine ((((finiteRate_add (finiteRate_weaken (velocity_prefix_rate hh hh1 S hd (scales_admissible certificate modulation upper B) m m $ by omega) hq1
    (by linarith [mul_nonneg outgoing.h_nonneg m.cast_add_one_pos.le])) (finiteRate_weaken (prefixVelocity_growth hh hh1 S hd m m) hq1 $
      show -A _ - 2 * (m + 1) ≤ _ by linarith) past_isOpen S.inPast hv e0) m le_rfl).weaken hq1 $ (neg_le_neg $ le_max_left ..).trans_eq $ by ring).add (hcorr.rate hh hh1 hlU (hq1.mono fun _ hx ↦ hx.2) m) hU hlU ((hv.add e0).mono fun _ hw ↦ ⟨hw.1, trivial⟩) hcorr.smooth).congr_on hU hlU fun w hw ↦ ?_
  erw [spatialCurl_add_on hU ((finalPotential_smooth certificate modulation upper B).mono fun _ hw ↦ ⟨hw.1, trivial⟩) (FieldControl.smooth $ Hcorr.clm potential) hw]
  simp [MixedPeriodicAssembly.velocity, add_assoc, finalPotential_sameCurl certificate modulation upper B hw.1]
  rfl
end NavierStokes.ActualPhysicalStageBounds
end

noncomputable section
namespace NavierStokes
open Filter Function Set ProblemStatement ActualCycleParameters ActualIterationLedger ActualPhysicalStageBounds CorrectionInitialization CorrectionState CutStageEstimates GermCandidateAssembly Metric MixedDiagonalExtensions Real SpatialCurl PhysicalWaveSum ActualCarrierGeometry PhysicalCurlCovariance
-- === NavierStokes.ActualMeanStageData ===
open ActualMeanPhysicalData AxisymmetricResidual ChartScales CorrectionInitialization.ActualPrimary GaugeMomentBalances
def radialSection (p : SlowPoint) :=
  (p.2.1, pack p.1 0 p.2.2)

-- === NavierStokes.OffplaneJetExtensions ===
namespace OffplaneJetExtensions
open GenericEndpointExtension EndpointCoordinates SpacetimeGluing
open JointResidualLimits (OneSidedExtension)
open SpacetimeEndpoint
variable {V} [NormedAddCommGroup V] [NormedSpace ℝ V] {h qbig : ℝ} {f : SpaceTime → V} {x : Space}

theorem extension_of_control [CompleteSpace V] {rate}
    (hh : 0 < h) (hh1 : h < 1 / 2) (hqbig : qbig ≤ 1)
    (hx : x 2 ≠ 0) (hqx : endpointRoot (2 * h) (x 2) < qbig)
    (hf : FieldControl h qbig f rate) :
    Nonempty $ OneSidedExtension f x := by
  obtain ⟨r, hr, hscale⟩ := mem_nhdsWithin_iff.mp $ (physicalQ_tendsto_endpoint hh hh1 hx).eventually $
    Ioo_mem_nhds (half_lt_self $ endpointRoot_pos _ hx) hqx
  let U := ball (1, x) r ∩ openPast 1
  have hU : IsOpen U := isOpen_ball.inter $ openPast_isOpen 1
  have hsub : U ⊆ physicalSublevel h qbig := fun w hw ↦ ⟨hw.2.1, (hscale hw).2⟩
  have hlocal := hf.smooth.mono hsub
  let χ : ContDiffBump ((1 : ℝ), x) :=
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  let F w := χ w • closedField U f w
  have hF : SmOn F $ closedPast 1 := by
    intro w hw
    by_cases hs : w ∈ tsupport F
    · have hcl : closure U ∈ 𝓝[closedPast 1] w := mem_nhdsWithin.mpr ⟨_, isOpen_ball, closedBall_subset_ball (half_lt_self hr) $ χ.tsupport_eq ▸ tsupport_smul_subset_left _ _ hs, closure_openPast 1 ▸ isOpen_ball.inter_closure⟩
      exact (χ.contDiff.contDiffWithinAt.smul $ closedField_contDiffOn hU ((convex_ball _ _).inter $ (convex_Iio 1).prod convex_univ) hlocal (fun m ↦
        let ⟨C, _, hm⟩ := hf.bound hh hh1 m
        (isCompact_Icc.bddAbove_image $ continuousOn_const.mul $ continuousOn_id.rpow_const fun q hq ↦
          .inl (hq.1.trans_lt' $ half_pos $ endpointRoot_pos _ hx).ne').imp fun K hK w hw ↦ (hm w (hsub hw) $ (hscale hw).2.le.trans hqbig).trans $ hK ⟨_, Ioo_subset_Icc_self (hscale hw), rfl⟩) w $ mem_of_mem_nhdsWithin hw hcl).mono_of_mem_nhdsWithin hcl
    · exact (contDiffAt_const.congr_of_eventuallyEq $ notMem_tsupport_iff_eventuallyEq.mp hs).contDiffWithinAt
  refine ⟨⟨smoothExtension hF, ball (1, x) $ r / 4, isOpen_ball,
    mem_ball_self $ by positivity, (smoothExtension_contDiff hF).contDiffOn, ?_⟩⟩
  intro w hw
  simpa [F, closedField, χ.one_of_mem_closedBall $ mem_closedBall.mpr hw.1.le, closureJet_eq hU hlocal ⟨ball_subset_ball (by linarith) hw.1, hw.2⟩] using smoothExtension_eqOn_past hF ⟨mem_Iic.mpr hw.2.1.le, trivial⟩

theorem extension_add {g : SpaceTime → V}
    (hf : Nonempty $ OneSidedExtension f x)
    (hg : Nonempty $ OneSidedExtension g x) :
    Nonempty (OneSidedExtension (fun w ↦ f w + g w) x) :=
  hf.map2 (fun ef eg ↦ ⟨_, ef.domain ∩ eg.domain,
    ef.isOpen.inter eg.isOpen, ⟨ef.mem, eg.mem⟩,
    (ef.smooth.mono inter_subset_left).add $ eg.smooth.mono inter_subset_right,
    fun _ ⟨⟨h1, h2⟩, h3⟩ ↦ by simp [ef.agrees ⟨h1, h3⟩, eg.agrees ⟨h2, h3⟩]⟩) hg
end OffplaneJetExtensions

-- === NavierStokes.ActualCandidateConstruction ===
open ActualCyclePreservation ActualInitialization ActualMeanPotentialRealization ActualPhysicalPrefixFields CoordinateAlgebra CyclePhysicalPrefixes FinalSlowBase
namespace ActualCandidateConstruction
open ActualCycleCoherence CylindricalResidual PhysicalResidualBridge ActualPrimaryCovariance ActualBaseResidual
variable (B N0)
def firstBand := max 4 $ bandFloor B N0
theorem firstBand_four : 4 ≤ firstBand B N0 := le_max_left _ _
def qbig := Q $ firstBand B N0
theorem qbig_pos : 0 < qbig B N0 := Q_pos _
def residualBand := firstBand B N0 + 1
theorem firstBand_le_residualBand : firstBand B N0 ≤ residualBand B N0 := Nat.le_succ _
theorem twice_residual_scale :
    2 * Q (residualBand B N0) = qbig B N0 := by
  rw [residualBand, Q_succ, qbig]
  ring
def physicalDomain :=
  physicalSublevel h $ qbig B N0
def basePressure B n :=
  ActualBaseResidual.basePressure certificate modulation upper B n
def angularNativeStages : ℕ → Scalar :=
  fun k ↦ Nat.casesOn k (state B N0 0).state.meanAng
    $ fun j ↦ (state B N0 $ j + 1).state.meanAng - (state B N0 j).state.meanAng
def pressureNativeStages : ℕ → Scalar :=
  fun k ↦ Nat.casesOn k (state B N0 0).state.pressure
    $ fun j ↦ (state B N0 $ j + 1).state.pressure - (state B N0 j).state.pressure
def pressureMeanStages : ℕ → PressureField :=
  fun j ↦ Atlas.field (firstBand B N0) (2 * A h) $ pressureNativeStages B N0 j
def streamNativeStages : ℕ → Scalar :=
  fun k ↦ Nat.casesOn k
    (initialStreamScalar B N0) $ cycleStreamScalar B N0
def streamMeanStages : ℕ → VelocityField :=
  fun j ↦ Atlas.angularField (firstBand B N0) (A h - 1 / 2) $ streamNativeStages B N0 j
def chartMeridional (B N0 n : ℕ) : ℕ → Components
  | 0 => meridionalComponents (state B N0 0).state.mean n
  | j + 1 =>
    let x := state B N0 j
    let p := fixedParameters B N0
    meridionalComponents (p.temporalIncrement x) n + meridionalComponents (p.rankIncrement x) n

theorem angularNativeStages_overlap {B N0} (hGeom : geometricThreshold ≤ N0) j :
    Atlas.OverlapLaw standardRegion.carrier (A h)
      $ angularNativeStages B N0 j :=
  j.casesOn (initialized_overlap B N0).angular $ angularIncrement_overlap B hGeom

abbrev nativeBase (B n : ℕ) : NativeFields :=
  (baseComponents (commonContext B) n, basePressure B n)

def nativeWaves (B N0 n : ℕ) : ℕ → NativeFields
  | 0 => ((state B N0 0).state.oscillation n, (state B N0 0).state.oscillatoryPressure n)
  | j + 1 =>
    let x := state B N0 j
    let p := fixedParameters B N0
    (p.particularVelocity x n + p.signedVelocity x n,
      p.particularPressure x n + p.signedPressure x n)

abbrev nativeMean (B N0 n j : ℕ) : NativeFields :=
  (chartMeridional B N0 n j + (fun z ↦ ![0, angularNativeStages B N0 j n z.1, 0]),
    fun z ↦ pressureNativeStages B N0 j n z.1)

def chartBase B a i n w := chartReadout a i (actualBandGraph n) w $ nativeBase B n

variable {a : ℝ} (ha : 0 < a) (i) (n : ℕ) {w : SpaceTime}
include ha
theorem chartBasePressure_eq (hw : w ∈ cartesianDomain a i) :
    (chartBase B a i n w).2 = pressure certificate modulation upper B w := by
  simp [chartBase, chartReadout, pressureMap_commonGraph (Q_pos n), basePressure, ActualBaseResidual.basePressure,
    pressureAtScale, physicalPoint_commonGraph (Q_pos n), ← mul_assoc, ← rpow_add (Q_pos n), polarCoordinates_back ha hw]
open TailGaugePotential in
theorem basePotential_curl_on_chart (ht : w.1 < 1) (hw : w ∈ cartesianDomain a i) :
    spatialCurl (finalPotential certificate modulation upper B) w =
      (chartBase B a i n w).1 := by
    rw [finalPotential_sameCurl certificate modulation upper B ht]
    refine (frame_inverse' ..).symm.trans $ congrArg _ ?_
    ext j
    simp [velocityMap]
    erw [← velocityAtScale_eq_baseComponents]
    simp [velocityAtScale, (physicalPoint_commonGraph (Q_pos n) h _).trans (polarCoordinates_back ha hw)]
    simp [commonGraph, ← mul_assoc, ← rpow_add (Q_pos n), polarCoordinates, ScaledGraph.map]
    exact commonGraph_mem_domain (Q_pos n) h _ (polarCoordinates_valid ha hw).1 ht
end ActualCandidateConstruction

-- === NavierStokes.CurrentSignedCurl ===
namespace ActualSignedBandFields
open ActualSignedCoherence ActualCurrentParticularPhysical ActualCurrentWaveSupport ValidDyadicBandCover ActualCurrentParticularBounds ActualWaveRegularityData ActualSignedStageControls ActualSignedOutputBounds ActualValidBandWaves ActualCycleAssembly LocalSignedRequest ActualSignedCommonDynamics
abbrev Label B N0 := ActualInitialization.Index B N0
variable {B N0 : ℕ} {w : SpaceTime}

variable (l : Label B N0) (u : State MeanPoint) (n : ℕ)
abbrev potentialCoefficient :=
  (copies l u).common.potentialAmplitude fullStrip (directions B) n
abbrev nativePair := primaryFields l n
  ((copies l u).common.amplitude n) ((copies l u).common.pressure n)

abbrev localMode :=
  primaryBandMode l n ((copies l u).common.amplitude n) ((copies l u).common.pressure n)

theorem off_carrier : OffCarrierZero l n
    ((copies l u).common.amplitude n) ((copies l u).common.pressure n) :=
  fun _ hz hc ↦ (refined_signed_zero_germs l standardStrip (request B u) n hz hc).imp (·.self_of_nhds) (·.2.1.self_of_nhds)

theorem mode_support : ModeSupport l (localMode l u) :=
  primary_support l $ off_carrier l u

open CopyAngularInvariance.Invariant ClosedNativeWaveIdentities.AngularData in
theorem periods (l : Label B N0) u n :
    ModePeriodic (nativePair l u n).1 (nativePair l u n).2 :=
  let g := raw_angles (request B u) (fullRequest_angle_frozen standardStrip _ _ _ u) l n
  primary_periods l n (tsum_invariant fun i ↦ (g i).cutoff.map₂ (g i).amplitude (· • ·)) (common_pressure_invariant g :)
variable {u}

theorem mode_eq_ordered (H : MeanStateRegularity.PrimitiveData geometry.region geometry.pa geometry.pb (commonContext B) u) (hfixed : (VariableGaugeMean.reconstructState geometry.gauge (commonContext B) u).pressure = u.pressure) (HS : ActualCycleCoherence.StateCoherent u) (l : Label B N0) {n m k}
    (hi : CommonWindow.index h n + k = CommonWindow.index h m)
    (hn : w ∈ band h n) (hm : w ∈ band h m) :
    localMode l u n w = localMode l u m w := by
  let x := nativePoint n w
  have hrequest := fullRequest_transport u H hfixed hi (HS n m k hi)
    (nativePoint_overlap hi hn hm)
  exact primary_mode_eq_ordered l hi (common_amplitude_of_request l u n m k hi x hrequest)
    (PhysicalResidualNaturality.weight_pressure (Q_pos n) (Q_pos m) h ▸ common_pressure_of_request l u n m k hi x hrequest)

variable {β : ℝ} (R : RequestJets β (request B u))
include R

theorem native_fields_smooth (l : Label B N0) n :
    SmOn (nativePair l u n).1 nativeDomain ∧ SmOn (nativePair l u n).2 nativeDomain :=
  primary_native_smooth l n ((signed_raw_full_regular l _ ((common_bounds R).amplitude.each l) n).mono
    inter_subset_left)
    ((signed_pressure_full_regular l _ $ (common_bounds R).pressure.each l).mono
      inter_subset_left) $ off_carrier l u n

open HarmonicCalculus LocalizedCurlRealization in
/-- The signed block is the native curl and pressure of the same band mode. -/
theorem mode_on_chart (l : Label B N0) n {a}
    (ha : 0 < a) i (hw : w ∈ cartesianDomain a i)
    (hb : w ∈ band h n) :
    let b := (parameters l).exactBlock ActualPrimaryBounds.strip (request B u)
    realizeWave (localMode l u n) w =
      chartReadout a i (actualBandGraph n) w (blockFields n b) := by
  simp [blockFields, exact_represents (request B u)
    (fullRequest_angle_frozen standardStrip _ _ _ u)]
  exact primary_mode_readout l ha hw hb ((signed_raw_full_regular l _ ((common_bounds R).amplitude.each l) n).mono inter_subset_left)
    (fun x hx ↦ by
      by_cases hs : x ∈ fullStrip.domain
      exact common_amplitude_tangent _ _ (cutoff_support l) _ fun k _ ↦ (phaseCell_or_localized_zero _ l n k hs).symm.imp (·.1.eq_of_nhds) fun hc ↦ (raw_tangent_germ _ hs hc).eq_of_nhds
      exact (congrArg _ (signed_common_raw_zero_outside _ _ _ hx.1 fun hr ↦ hs $ strip_domain_eq.ge ⟨hx.1, hr⟩).1).trans $ by simp [normalDot]) (native_fields_smooth R l n).1 $ periods ..

theorem mode_bounds :
    PhysicalModeJets (fun (l : Label B N0) ↦ localMode l u)
      (fun m ↦ h * (β + 1) - modeLoss m) := by
  have he : β + 1 / 2 + 1 / 2 = β + 1 := by ring
  exact physical_mode_bounds 1 (he ▸ (common_bounds R).potential) (he ▸ (common_bounds R).pressure)
    (fun l n z hz ↦ common_potential_or_zero (copies l u) _ (cutoff_support l) fullStrip (directions B)
      fun k _ ↦ (phaseCell_or_localized_zero _ l n k hz).imp_left (·.1.1)) ActualCurrentCarrierJets.primaryCarrier_character
    (native_fields_smooth R) (periods · u) (mode_support · u)

end ActualSignedBandFields

-- === NavierStokes.ActualCandidateAssembly ===
namespace ActualCandidateAssembly
open ActualCycleCoherence (state)
open ActualCurrentParticularPhysical (localMode)
open ActualCandidateConstruction InitializedPhysicalBackground ActualCurrentWaveSupport ActualCycleResidualBounds ActualValidBandWaves GluedStageEstimates TailGaugePotential SpatialLocalization
open ActualParticularCycleData (postParticular postParticular_reconstructed)
open MixedPeriodicAssembly (periodicVelocity)
open StageBundle (pack wave direct)
open TimeLocalization (activatedPressure activatedVelocity)
variable {a : ℝ} {w : SpaceTime} (B N0 : ℕ)
def directStages j :=
  Atlas.angularField (firstBand B N0) (A h) $ angularNativeStages B N0 j
abbrev meanStage j :=
  pack (streamMeanStages B N0 j) (directStages B N0 j) $ pressureMeanStages B N0 j

def waveModes : ℕ → Finset (ℤ ⊕ Unit)
  | 0 => {Sum.inr ()}
  | j + 1 => (ParticularWaveAssembly.modes (state B N0 j).residualBand).disjSum {()}

def waveMode : ℕ → ActualInitialization.Index B N0 → ℤ ⊕ Unit → ℕ → SpaceTime → Space × ℝ
  | 0, l, k => k.elim (fun _ _ _ ↦ 0) fun _ ↦ InitialBandFields.localMode l
  | j + 1, l, k =>
    let x := state B N0 j
    k.elim (localMode x l) fun _ ↦ ActualSignedBandFields.localMode l (postParticular x)

def waveStages j :=
  ValidDyadicBandCover.field h (firstBand B N0) (bandSum (waveModes B N0 j) (waveMode B N0 j))

def stages j :=
  (if j = 0 then baseFields B else 0) +
    (wave ∘ waveStages B N0 j + meanStage B N0 j)

theorem stage_direct j :
    direct ∘ stages B N0 j = directStages B N0 j := by
  unfold stages
  aesop
theorem base_stage_smooth j :
    SmOn (if j = 0 then baseFields B else 0) (physicalDomain B N0) := by
  split
  · exact ((finalPotential_smooth certificate modulation upper B).prodMk $ contDiffOn_const.prodMk
      $ pressure_smooth certificate modulation upper B).mono fun _ hw ↦ ⟨hw.1, trivial⟩
  · exact contDiffOn_const

section
variable (hN : geometricThreshold ≤ N0)

open ActualCurrentParticularBounds (PhysicalModeJets modeLoss) in
open CorrectionInitialization.CommonWindow (index) in
open ValidDyadicBandCover (band) in
structure WaveModeControl (j : ℕ) (k : ℤ ⊕ Unit) : Prop where
  support : ∀ l, ModeSupport l (waveMode B N0 j l k)
  agree : ∀ l n m d w, index h n + d = index h m → w ∈ band h n → w ∈ band h m →
    waveMode B N0 j l k n w = waveMode B N0 j l k m w
  jets : PhysicalModeJets (fun l ↦ waveMode B N0 j l k) (fun m ↦ gain h j - modeLoss m)

include hN
open ActualCurrentParticularBounds (modeLoss)
variable {B N0}
open ActualCurrentParticularBounds ActualParticularStageControls ActualParticularCycleData ActualCurrentCarrierJets ActualCurrentParticularPhysical ActualSignedBandFields InitialBandFields Finset WeightedJets ActualParticularPotentialCoherence ActualSignedStageControls in
theorem wave_mode_control {j k} (hk : k ∈ waveModes B N0 j) : WaveModeControl B N0 j k := by
  cases j
  · cases mem_singleton.mp hk
    exact ⟨mode_support,
      fun l _ _ _ _ hi _ _ ↦ mode_eq_ordered l hi,
      mono_gain mode_bounds (fun _ ↦ Q_le_one _)
        fun m ↦ sub_le_sub_right (by simp [gain, outgoing.h_nonneg]) _⟩
  rename_i j
  cases k
  · rename_i k
    let H := state_invariant B N0 hN j
    have hk : k ≠ 0 := by simp_all [waveModes]
    obtain ⟨C, C'⟩ := state_coherent B N0 hN j
    have hs l := current_mode_support hN _ l (H.inputSupport l) k
    exact ⟨hs,
        fun l n m d w hi hn hm ↦ (nativePoint_bandMap hi ▸ fields_band_full _ l H n m d hi (C n m d hi) (C' l n m d hi) k hk _ $ nativePoint_overlap hi hn hm).elim physicalMode_eq_of_transport,
        (have hb := common_bounds _ H.inputSupport hN k hk $ native_source_class H hk
        physical_mode_bounds k hb.potential hb.pressure
          (fun l n _ hz ↦ common_potential_or_zero _ _ (data_cutoff_support _ l k) _ _ fun k' hk' ↦ (data_control_cover _ H.inputSupport hN l k n k' hz hk').imp_left
            (controlPatch_phaseCell l n k' ·))
          (congrFun $ actualCarrier_character · k ·)
          (native_smooth_of_invariant H hN · hk ·)
          (nativeMode_periodic _ · k)
          hs).mono_gain (fun _ ↦ Q_le_one _)
          fun m ↦ sub_le_sub_right (gain_le_current_exponent j) _⟩
  have R := state_meanGain B N0 hN j
  exact ⟨(mode_support · $ postParticular _),
        fun l _ _ _ _ ↦ mode_eq_ordered R.primitive
          (congrArg (·.pressure) postParticular_reconstructed)
          (state_wave_overlaps B N0 hN j · · · · |>.1) l,
        (mode_bounds $ requestJets_from_residuals geometry rfl
          (commonContext B) _ _ R.primitive postParticular_reconstructed R.theta R.axial).mono_gain (fun _ ↦ Q_le_one _) fun m ↦ by linarith only [wave_gain j]⟩

theorem wave_compatible j :
    ValidDyadicBandCover.Compatible h (firstBand B N0) (bandSum (waveModes B N0 j) (waveMode B N0 j)) :=
  compatible_modes _ (fun n m d w hi hn hm l _ hk ↦ (wave_mode_control hN hk).agree l n m d w hi hn hm)
    (fun l _ hk ↦ (wave_mode_control hN hk).support l)
open ValidDyadicBandCover CurrentParticularLabelBounds ActualPrimaryCovariance LabelSumBounds Finset in
theorem wave_controls j :
    FieldControl h (qbig B N0) (waveStages B N0 j) (gain h j - modeLoss ·) :=
  field_control hpos hhalf (firstBand_four B N0)
    (field_germ hpos hhalf (wave_compatible hN j) ·) le_rfl $ window_sum (w := fun _ _ ↦ 1)
    (WeightedJets.sum _ (fun _ _ _ ↦ zero_le_one) fun _ hk ↦ (wave_mode_control hN hk).jets)
    (fun n ↦ (band_open hpos hhalf n).inter isOpen_const)
    (fun _ _ _ ↦ zero_le_one) _ _
    (fun _ ↦ signedLabelOf_injective.injOn) (fun _ l _ ↦ l.1.val.property.1)
    _ _ (fun n w hw ↦ ((((physicalQ_smoothAt hpos hhalf hw.1.1).continuousAt.log (physicalQ_pos hpos hhalf hw.1.1).ne').neg.div_const _).prodMk (by have := PolarCharts.radius_continuous; fun_prop)).continuousWithinAt)
    (fun n l _ w hw hn ↦ refinedCarrier_window hN hw.1 (by
      by_contra ho
      exact hn $ sum_eq_zero fun k hk ↦ (wave_mode_control hN hk).support l n w hw.1 ho))
open ActualInitialMean PhysicalMeanJetBounds in
theorem mean_control j :
    FieldControl h (qbig B N0) (meanStage B N0 j) (gain h j - modeLoss ·) := by
  have h4 := firstBand_four B N0
  rcases j with _ | j <;> [obtain ⟨ha, hp, hs⟩ : _ ∧ _ ∧ _ := ⟨(initial_cumulative_bounds B N0).velocity.angular,
    (initial_cumulative_bounds B N0).pressure, initial_stream_class B N0⟩; (obtain ⟨ha, hp, hs⟩ := state_meanRates B N0 hN j; have := mean_gain j)]
  all_goals refine ((angularControl h4 le_rfl ?_ ?_ hs).weaken ?_).prodMk $
    ((angularControl h4 le_rfl ?_ ?_ ha).weaken ?_).prodMk $
    (readoutControl h4 le_rfl ?_ ?_ hp (fun _ ↦ 1) (fun _ ↦ 1) (.const_fixed 1) fun _ _ ↦ rfl).weaken ?_
  all_goals try (intro; unfold modeLoss loss A gain at *; nlinarith [hpos, kappa_small])
  exacts [initialStream_overlap B N0, initialStream_moving B N0, (initialized_overlap B N0).angular,
    (initial_mean_moving B N0).angular, (initialized_overlap B N0).pressure, initial_pressure_moving B N0,
    stream_overlap B hN j, stream_moving B hN j, angularIncrement_overlap B hN j, angularIncrement_moving B hN j,
    pressureIncrement_overlap B hN j, pressureIncrement_moving B hN j]
open Finset Classical Atlas ActualPolarCoverage ValidDyadicBandCover PhysicalMeanJetBounds in
theorem stages_exterior (hw : w ∈ physicalDomain B N0) (he : w ∉ active) j :
    stages B N0 j w = if j = 0 then baseFields B w else 0 := by
  obtain ⟨ht, hq⟩ := hw
  obtain ⟨n, hn, hb⟩ := exists_band hpos hhalf ht hq.le
  have key {d f} (C : OverlapLaw _ d f) (Hm : MovingField ..) :=
    (field_eq C hn hb).trans $ of_not_not fun hne ↦ he $ (profileRadius_mem_iff_active ht).mp $
      graph_profileRadius_eq hpos hhalf n ht ▸ band_ratio_of_nonzero hpos hhalf
        (fun n _ ↦ Hm.supported n) hn ht (band_iff.mp hb).2 hne
  have : meanStage B N0 j w = 0 := by
    cases j
    all_goals refine Prod.ext (smul_eq_zero_of_left (key ?_ ?_) _) $ Prod.ext (smul_eq_zero_of_left (key (angularNativeStages_overlap hN _) ?_) _) (key ?_ ?_)
    exacts [initialStream_overlap B N0, initialStream_moving B N0, (initial_mean_moving B N0).angular, (initialized_overlap B N0).pressure, initial_pressure_moving B N0, stream_overlap B hN _, stream_moving B hN _, angularIncrement_moving B hN _, pressureIncrement_overlap B hN _, pressureIncrement_moving B hN _]
  simp [stages, show waveStages B N0 j w = 0 from dite_eq_right_iff.2 fun hx ↦ sum_eq_zero fun l _ ↦ sum_eq_zero fun k hk ↦ ((wave_mode_control hN hk).support l).exterior (choose_spec hx) he, this, ite_apply]
theorem correction_control j :
    FieldControl h (qbig B N0) (wave ∘ waveStages B N0 j + meanStage B N0 j)
      (gain h j - modeLoss ·) :=
  ((wave_controls hN j).clm wave).add $ mean_control hN j
open Atlas CorrectionStep.CycleParameters LiftedMeanResidual Matrix MeanIncrementBounds ActualCurrentParticularPhysical Prod ActualSignedStageControls Finset in
theorem stageRealizations :
    StageRealizations B N0 (residualBand B N0) (qbig B N0) $ stages B N0 := by
  intro n hn a ha i k w hw
  have hn' := (firstBand_le_residualBand B N0).trans hn
  have hu : slowPair (PhysicalMeanJetBounds.graph h n w) ∈ standardRegion.carrier :=
    (show _ = PhysicalMeanJetBounds.graph h n w from congrArg fst (wavePoint_eq_graph ha h n hw.2.1)) ▸ hw.2.2.2.1
  have ra {F G} (hF : SmOn F $ physicalDomain B N0) (hG : SmOn G $ physicalDomain B N0) : realize (F + G) w = realize F w + realize G w :=
    Prod.ext (by
      simp [MixedPeriodicAssembly.velocity]
      erw [spatialCurl_add_on (physicalSublevel_open hpos hhalf _) (contDiff_fst.comp_contDiffOn hF) (contDiff_fst.comp_contDiffOn hG) hw.1, add_add_add_comm]) rfl
  rw [stages, ra (base_stage_smooth B N0 k) (correction_control hN k).smooth,
    ra (wave.contDiff.comp_contDiffOn (wave_controls hN k).smooth) (mean_control hN k).smooth]
  let L := chartReadout a i (actualBandGraph n) w
  trans L ((if k = 0 then nativeBase B n else 0) + (nativeWaves B N0 n k + nativeMean B N0 n k))
  · simp only [map_add]
    congr 2
    · split
      · exact Prod.ext ((add_zero _).trans $ basePotential_curl_on_chart B ha i n hw.1.1 hw.2.1) (chartBasePressure_eq B ha i n hw.2.1).symm
      · simp [MixedPeriodicAssembly.velocity, spatialCurl, curl]
    · trans realizeWave (waveStages B N0 k) w
      · exact Prod.ext (add_zero _) rfl
      have hb := band_iff.mpr ⟨hw.1.1, hu⟩
      have G := realize_glued_modes (wave_compatible hN k) hn' hb
        (fun l _ hk ↦ (wave_mode_control hN hk).jets.smoothAt (n, l) w
          ⟨hb, le_trans (firstBand_four B N0) hn'⟩) L
      rcases k with _ | j
      · open InitialBandFields in exact (G (fun l _ ↦ blockFields n $ primaryBlock l) fun l k hk ↦ mem_singleton.mp hk ▸ mode_on_chart l n ha i hb hw.2.1).trans $ congrArg L $ by simpa only [waveModes, sum_singleton] using! sum_native B N0 n
      let x := state B N0 j
      let H := state_invariant B N0 hN j
      refine (G (fun l k ↦ k.elim (nativeModeFields x l · n) fun _ ↦ blockFields n $ (fixedParameters B N0).signedBlock x l) fun l k hk ↦ ?_).trans $ congrArg L $ by ext; all_goals open LabelSumBounds in simp [nativeWaves, particularVelocity, signedVelocity, particularPressure, signedPressure, fieldSum, fst_sum, snd_sum, x, waveModes, sum_nativeModeFields, sum_add_distrib]
      rcases k with k | k
      · have hj := (mem_erase.1 (inl_mem_disjSum.1 hk)).1
        exact mode_readout ha hw.2.1 hb (nativeMode_periodic x l k n) _
          (native_smooth_of_invariant H hN l hj n).1 (congrArg (·.re) $ congrFun (nativePotential_curl_of_invariant H hN l k hj n $ native_positive_on_chart ha hw.2.1 hb) ·) rfl
      · have R := state_meanGain B N0 hN j
        exact ActualSignedBandFields.mode_on_chart (requestJets_from_residuals geometry rfl
          (commonContext B) _ _ R.primitive postParticular_reconstructed R.theta R.axial) l n ha i hw.2.1 hb
    · obtain ⟨⟨h1, -⟩, h2, -⟩ := hw
      refine Prod.ext ?_ $ pressure_field ?_ ha i n hn' h1 hu h2
      simp [MixedPeriodicAssembly.velocity, show directStages B N0 k w = _ from
        angular_field (angularNativeStages_overlap hN k) ha i n hn' h1 hu h2, L, chartReadout]
      all_goals cases k
      · open ActualInitialCoherence in
        exact (stageStream_curl (primary_on_overlap B N0) (primary_primitive B N0) rfl (temporal_primitive B N0)
          n hn' ha i h1 hu h2).trans $ by
            erw [← meridionalComponents_updated, ← initialized_mean]
            rfl
      exacts [(stageStream_curl (state_wave_overlaps B N0 hN _ · · · · |>.2) (state_waveData B N0 hN _).signedPrimitive rfl (state_waveData B N0 hN _).signedPrimitive.temporal n hn' ha i h1 hu h2).trans (by rfl), (initialized_overlap B N0).pressure,
        pressureIncrement_overlap B hN _]
  trans L (increment (fun j ↦ stateFields (commonContext B) (basePressure B n) (state B N0 j).state n) k)
  · congr 1
    cases k
    all_goals ext z j
    all_goals try fin_cases j
    all_goals simp [increment, stateFields, incrementComponents_eq, nativeWaves, chartMeridional, angularNativeStages, pressureNativeStages, meridionalComponents, tripleVector, State.meanAng, State.totalPressureIncrement, state, next_mean, next_oscillation, next_oscillatoryPressure, updated, vecHead, vecTail]
    all_goals ring
  cases k; rfl; exact L.map_sub ..
end

open SolenoidalDiagonal MixedDiagonalResidual ActualPolarCoverage AxisPreservation StageBundle OffplaneJetExtensions SlowBaseEndpoint DirectAngularDiagonal AxisymmetricFields CylindricalResidual PhysicalMeanJetBounds Finset ActualPrimaryCovariance ActualCurrentParticularBounds in
theorem selected_axis_witness :
  ∃ ASum BSum, ∃ PSum, ∃ forcing,
    CandidateProperties
      (activatedVelocity $ periodicVelocity ASum BSum)
      (activatedPressure $ periodicPressure PSum) forcing ∧
    AxisBlowup (activatedVelocity (periodicVelocity ASum BSum)) :=
  let N0 := startingThreshold 0
  have hN : geometricThreshold ≤ N0 := le_max_right _ _
  have hq := qbig_pos 0 N0
  have hU := physicalSublevel_open hpos hhalf (qbig 0 N0)
  have hcorr := correction_control (B := 0) hN
  have hsupp {f : StageBundle.Field}
      (hz : ∀ w ∈ physicalDomain 0 N0, w ∉ active → f w = 0) :
      SublevelShrinkingSupport h (PrimaryTargetBounds.rightRadius nominal) (qbig 0 N0) f := fun w ht hq hn ↦
    (div_le_iff₀ $ sqrt_pos.mpr $ physicalQ_pos hpos hhalf ht).mp
      ((profileRadius_mem_iff_active ht).mpr $ of_not_not $ hn ∘ hz w ⟨ht, hq⟩).2
  exists_candidate_witness_of_finite_stages hpos hhalf
    hq (by
      have := hpos
      have hs : ∀ j, SmOn (stages 0 N0 j) (physicalDomain 0 N0) := fun j ↦
        (base_stage_smooth 0 N0 j).add (hcorr j).smooth
      have hraw : ∀ j, 1 ≤ j → FieldControl h (qbig 0 N0) (stages 0 N0 j) (gain h j - modeLoss ·) := by
        rintro (_ | k) hj
        · omega
        simpa only [stages, Nat.succ_ne_zero, ite_false, zero_add] using! hcorr _
      refine exists_physical_schedule_residual_zero
        (Lbg := MixedFiniteBackground.loss initialLoss modeLoss)
        hpos hhalf hq hs hraw ?_ ?_ (fun _ _ _ ↦ by unfold gain; gcongr) ((tendsto_natCast_atTop_atTop.const_mul_atTop hpos).atTop_div_const $ by norm_num)
        activeExterior_open (fun j hj w hw ↦ by simpa [hj.ne'] using stages_exterior hN hw.1 hw.2.2 j) ?_
        (finite_residual_rates hN ((firstBand_four 0 N0).trans $ firstBand_le_residualBand 0 N0)
          (twice_residual_scale 0 N0).le hs (stageRealizations hN) fun w hw ↦ stages_exterior hN
          ⟨hw.1.1, hw.2.2.trans_le $ Q_antitone $
            firstBand_le_residualBand 0 N0⟩ hw.1.2)
      all_goals try intros; unfold gain; positivity
      intro J m
      let T := fun w ↦ ∑ j ∈ range J, stages 0 N0 (j + 1) w
      have ht : FieldControl h (qbig 0 N0) T (-modeLoss ·) :=
        WeightedJets.sum _ (by simp)
          fun j _ ↦ (hraw _ j.succ_pos).weaken fun _ ↦
            neg_le_sub_iff_le_add.2 $ le_add_of_nonneg_left $ by unfold gain; positivity
      have hv := ht.velocity hU (fun _ ↦ neg_le_neg $ le_max_left ..) fun _ ↦ neg_le_neg $ le_max_right ..
      refine .congr_on (.add (.weaken ?_ ?q $ neg_le_neg $ le_max_left ..)
        ((hv.rate hpos hhalf ?l (Eventually.mono ?q fun _ ↦ And.right) m).weaken ?q $ neg_le_neg $ le_max_right ..)
        hU ?l (smooth_velocity hU (hs 0)) hv.smooth) hU ?l ?_
      · unfold MixedDiagonalResidual.velocity MixedPeriodicAssembly.velocity
        rw [stage_direct]
        exact initial_rate 0 N0 _
            (by simpa [gain] using! hcorr 0)
            hq inf_le_left (by
          filter_upwards [endpoint_past.filter_mono inf_le_left, mem_inf_of_right (mem_principal_self _)] with w ht hw
          exact (of_not_not fun h ↦ hw ⟨ht, h⟩).2.trans $ le_max_right ..) m
      · exact (endpoint_q_small hpos hhalf).filter_mono inf_le_left
      · exact (endpoint_sublevel hpos hhalf hq).filter_mono inf_le_left
      intro w hw
      simp [show DiagonalJetBounds.uncutPrefix (stages 0 N0) _ = T + stages 0 N0 0 from
        funext fun w ↦ sum_range_succ' _ _, MixedPeriodicAssembly.velocity]
      erw [spatialCurl_add_on hU (potential.contDiff.comp_contDiffOn ht.smooth)
        (potential.contDiff.comp_contDiffOn (hs 0)) hw]
      simp
      abel) (fun j ↦
      have key b : angularField b = rotationField (rate b) := by
        ext w i
        fin_cases i
        all_goals simp [angularField, rotationField, rate, profilePoint, radialEnergy, PolarCharts.radius, cylPoint, angularVector, PhysicalPolarChart.rotationMap, horizontal, connection, vertical, coordinateVector, radius, PhysicalGraphBounds.radialProjection, div_eq_mul_inv, mul_assoc, mul_comm]
      stage_direct .. ▸ ⟨_, (funext fun w ↦ congrArg (· • _) $ Atlas.field_congr_point (angularNativeStages_overlap hN j) $ by
          simp [radialSection, cylPoint, PolarCharts.radius, radius, PhysicalGraphBounds.radialProjection]).trans
          $ key (Atlas.field _ _ _ ∘ radialSection)⟩)
    (fun j hj ↦ hsupp fun _ hw he ↦ by
      simp [stages_exterior hN hw he, hj])
    (fun x hx hxz ↦ (extension_prod (finalPotential_awayExtensions certificate modulation upper 0 x hx) $
      extension_prod (extension_of_eventually_zero .rfl)
        (final_pressure_awayExtensions certificate modulation upper 0 x hx)).elim $
      extension_of_eventuallyEq $ (eventually_zero_of_shrinking_support hpos hhalf hq hx hxz).mono fun _ hw ↦
        eq_of_sub_eq_zero $ hw _ $ hsupp fun _ hw he ↦ sub_eq_zero_of_eq $ stages_exterior hN hw he 0)
    (fun x hx hqx j ↦ extension_add (by
      split
      · exact extension_prod (finalPotential_awayExtensions certificate modulation upper 0 x $ by aesop)
          (extension_prod (extension_of_eventually_zero .rfl) ⟨finalPressureNonzeroAxial certificate modulation upper 0 hx⟩)
      exact extension_of_eventually_zero .rfl) $
      extension_of_control hpos hhalf (Q_le_one _) hx hqx (hcorr j))
    fun a ↦ by
      apply (axis_tendsto ..).congr'
      have := physicalQ_origin_tendsto hpos hhalf
      filter_upwards [self_mem_nhdsWithin, this.eventually $ gt_mem_nhds hq,
        (this.const_mul (a 0)).abs.eventually $ gt_mem_nhds (a := 1 / 2) $ by simp] with t ht hs hc
      have := activeExterior_open.inter hU
      have hm := this.mem_nhds ⟨⟨ht, axis_not_active ht rfl⟩, ht, hs⟩
      have := (potentialSum_exterior this (mem_of_mem_nhds hm) (physicalQ_smoothAt hpos hhalf ht).continuousAt hc
        fun j hj w hw ↦ by simpa [hj.ne'] using stages_exterior hN hw.2 hw.1.2 j).trans
        (eventually_of_mem hm fun _ hw ↦ by simpa using stages_exterior hN hw.2 hw.1.2 0)
      exact congrArg norm ((congrArg₂ (· + ·) (spatialCurl_eq_of_eventuallyEq $ this.fun_comp potential) $ congrArg direct this.eq_of_nhds).trans $ (add_zero _).trans
        $ finalPotential_sameCurl certificate modulation upper 0 ht).symm

end ActualCandidateAssembly

end NavierStokes
end
