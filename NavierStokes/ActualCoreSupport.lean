import NavierStokes.ActualPrimaryCovariance

/-!
# Actual core support

Base residual states at band scales, rank-state coherence, cross-stage mean composition, initial
coherence and mean equations, copy dynamics, signed-stage controls, excluded Gaussian errors,
carrier geometry and transport, and the refined carriers with positive core support.
-/

open NavierStokes.PhysicalResidualBridge (ScaledGraph)
open NavierStokes.PhysicalGraphBounds (bandGrowth)
open NavierStokes.CorrectionInitialization.ActualPrimary (standardStrip preparedFor preparedDomain signedCoefficients)
attribute [local simp] Prod.slowPair Prod.torusCoord
open scoped BigOperators ContDiff Topology InnerProductSpace

noncomputable section
namespace NavierStokes
open Filter Function MeasureTheory Set WeightedClasses GaugeDebtIncrement HarmonicFields HarmonicMeanInteraction HarmonicResidual HarmonicWaveInteraction LocalRankDefect MeanIncrementBounds ParticularWaveAssembly VariableGaugeMean WaveStateRegularity CorrectionState PhysicalMeanDomain BaseContextAssembly BaseResidual PhysicalResidualNaturality ActualPrimaryCoherence MeanStateRegularity HarmonicCalculus
open BaseChartJets (bandCylinder bandCylinder_smooth)

namespace GaugeStateCoherence
def bandOverlap (h : ℝ) (U : Set R2) n m := U ∩ (bandSlowEquiv h n m) ⁻¹' U

theorem bandOverlap_open {h U n m} (hU : IsOpen U) : IsOpen (bandOverlap h U n m) := hU.inter $ hU.preimage $ by fun_prop
end GaugeStateCoherence

-- === NavierStokes.ActualBaseResidual ===
namespace ActualBaseResidual
open PhysicalResidualBridge AxisymmetricResidual ChartScales CoordinateAlgebra CylindricalResidual FinalSlowBase GaugeStateCoherence LiftedMeanResidual LinearWaveResidual Real SlowBorelBase SlowResidualMatching AxisymmetricFields ProblemStatement LeadingStress CommonBaseContext PressureStream BaseChartJets PhysicalParticularWave MeanChartCompatibility
open ScaledGraph hiding velocity
open MeanIncrementBounds.Operators hiding radius
def physicalPoint h Q x :=
  cartesianCylinder (bandCylinder h Q x)
theorem physicalPoint_time {h Q} (hQ : 0 < Q) {x}
    (hx : 0 < x.1.slowPair.1) : (physicalPoint h Q x).1 < 1 :=
  bandPoint_time hQ hx
section
variable {q : ℝ} (hq : 0 < q) (h : ℝ) (k : ℕ) {z : SpaceTime}
include hq

theorem physicalPoint_commonGraph :
    physicalPoint h q ((commonGraph q h k).map z) = cartesianCylinder z := by
  simp [physicalPoint, commonGraph_map hq h k, meanChart_symm_apply, chart]
  field_simp
  simp

theorem commonGraph_mem_domain (hr : 0 < z.2 0) (ht : z.1 < 1) :
    (commonGraph q h k).map z ∈ positiveRadialChart := by
  rw [commonGraph_map hq h k, meanChart_symm_apply]
  exact ⟨div_pos hr (sqrt_pos.2 hq), div_pos (sub_pos.mpr ht) hq⟩
end
section
variable {Q : ℝ} (hQ : 0 < Q) (h : ℝ)
include hQ
theorem scale_identities :
    Q ^ D h * Q ^ h = sqrt Q ∧
    Q * Q ^ h = Q ^ A h * sqrt Q ∧
    Q ^ h = Q ^ A h * 1 / sqrt Q ∧
    (Q ^ A h) ^ 2 * sqrt Q =
      Q ^ (2 * A h + 1 / 2) := by
  rw [sqrt_eq_rpow]
  have := fun a b : ℝ ↦ (rpow_add hQ a b).symm
  and_intros
  grind [D]
  grind [A, rpow_one]
  simp [A, ← rpow_sub hQ]
  grind
theorem cylinderPullback k :
    PullbackData positiveRadialChart past (bandCylinder h Q)
      (sqrt Q) (Q ^ A h)
      coordinateRadius
      (spaceDirection 0) (spaceDirection 1)
      (spaceDirection 2) physicalTimeDirection
      (ScaledGraph.radial $ commonGraph Q h k) angularDirection
      (ScaledGraph.axial $ commonGraph Q h k)
      (ScaledGraph.temporal $ commonGraph Q h k) radius := by
  have := scale_identities hQ h
  refine ⟨positiveRadialChart_open, past_isOpen, (bandCylinder_smooth h Q).contDiffOn,
    fun x hx ↦ ⟨physicalPoint_time hQ hx.2, trivial⟩,
    contDiffOn_const, contDiffOn_const, contDiffOn_const,
    ?_, ?_, ?_, ?_, by simp [coordinateRadius, radius]⟩
  all_goals intro x _; ext i <;> try fin_cases i
  all_goals simp [radial, spaceDirection, coordinateVector, angularDirection, ScaledGraph.axial, commonGraph, ScaledGraph.temporal, liftDirection, physicalTimeDirection, this.1, this.2.1]
end
theorem velocityComponents_smooth {u}
    (hu : SmOn u past) :
    SmOn (velocityComponents u) past := (contDiff_frame.comp (projection 1).contDiff.snd'.neg).contDiffOn.clm_apply $ hu.comp cartesianCylinder_smooth.contDiffOn fun _ ↦ id
theorem tangentialStressForce_components theta axial
    t q (hr : 0 < q 0) :
    frame (-(q 1))
      (tangentialStressForce theta axial t $ chart q) =
      pack 0
        (-radialDivergence 2 theta (t, (q 0^2 / 2, q 2)))
        (-radialDivergence 1 axial (t, (q 0^2 / 2, q 2))) := by
  convert frame_inverse (q 1) _ using 2
  unfold tangentialStressForce profilePoint radialEnergy chart
  simp [frame_apply, hr.le, mul_div_cancel₀, hr.ne', neg_div, mul_pow, ← mul_add]
variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F} (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness ld) (upper B)
section
variable (Q) (x : WavePoint)
def pressureAtScale :=
  Q ^ (2 * A F.h) *
    pressure H v upper B (physicalPoint F.h Q x)
def errorAtScale := fun i ↦
  Q ^ (2 * A F.h + 1 / 2) *
    frame (-x.2)
      (error H v upper B $ physicalPoint F.h Q x) i
def velocityAtScale := fun i ↦
  Q ^ A F.h *
    frame (-x.2)
      (velocity H v upper B $ physicalPoint F.h Q x) i
end
def basePressure n :=
  pressureAtScale H v upper B $ Q n
def baseError n :=
  errorAtScale H v upper B $ Q n
section
variable {Q : ℝ} (hQ : 0 < Q)
include hQ
theorem pressureAtScale_smooth :
    SmOn (pressureAtScale H v upper B Q) positiveChart := contDiffOn_const.mul $ (pressure_smooth H v upper B).comp
    (cartesianCylinder_smooth.comp $ bandCylinder_smooth ..).contDiffOn fun _ hx ↦ ⟨physicalPoint_time hQ hx, trivial⟩
theorem errorAtScale_smooth i :
    SmOn (errorAtScale H v upper B Q · i) positiveChart := contDiffOn_const.mul $ ((contDiff_frame.comp contDiff_snd.neg).contDiffOn.clm_apply $ (error_smooth H v upper B).comp (cartesianCylinder_smooth.comp $ bandCylinder_smooth _ Q).contDiffOn fun _ hx ↦ ⟨physicalPoint_time hQ hx, trivial⟩).continuousLinearMap_comp $ projection i
end
variable (index : ℕ → ℕ) (n)
theorem velocityAtScale_eq_baseComponents {x}
    (hx : x ∈ positiveRadialChart) :
    velocityAtScale H v upper B (Q n) x =
      baseComponents (context H v upper B index) n x := by
  ext i
  fin_cases i <;>
    simp [velocityAtScale, ← angularBase_physical, ← axialBase_physical, hx.1, hx.2, show frame (-x.2)
      (velocity H v upper B $ physicalPoint F.h (Q n) x) =
        velocity H v upper B (BaseContextAssembly.physicalPoint F.h n x.1) by
    have e x := (stream_df (scales_strictMono H v upper B) F.h_pos F.h_lt_half (coefficients_smooth H v) W.norm (physicalPoint_time (h := F.h) (Q_pos n) hx.2) x).elim (velocity_from_potential_at _)
    unfold FinalSlowBase.velocity baseVelocity
    erw [e, e]
    simp [AxisymmetricResidual.velocity, componentX, componentY, lift, profilePoint, radialEnergy, frame_apply, chart]
    ring_nf
    rw [cos_sq']
    ring_nf]
  all_goals rfl
theorem baseComponents_smooth i :
    SmOn (baseComponents (context H v upper B index) n · i)
      positiveRadialChart :=
  ((contDiffOn_const.mul $ ((contDiff_frame.comp contDiff_snd.neg).contDiffOn.clm_apply $ (velocity_smooth H v upper B).comp
    (cartesianCylinder_smooth.comp $ bandCylinder_smooth ..).contDiffOn fun _ hx ↦ ⟨physicalPoint_time (Q_pos n) hx, trivial⟩).continuousLinearMap_comp $ projection i).mono
    fun _ ↦ And.right).congr fun _ hx ↦ congrFun (velocityAtScale_eq_baseComponents H v upper B index n hx).symm i
theorem fixed_base_residual {x} (hx : x ∈ positiveRadialChart) i :
    graphResidual (Q n ^ F.h) radius
      (ScaledGraph.radial $ commonGraph (Q n) F.h $ index n)
      angularDirection
      (ScaledGraph.axial $ commonGraph (Q n) F.h $ index n)
      (ScaledGraph.temporal $ commonGraph (Q n) F.h $ index n)
      (baseComponents (context H v upper B index) n)
      (basePressure H v upper B n) x i =
      virtualDivergence (context H v upper B index) n x i +
        baseError H v upper B n x i := by
  have hQ := Q_pos n
  have hs := scale_identities hQ F.h
  erw [← congrFun (graphResidual_germ
    (eventually_of_mem (positiveRadialChart_open.mem_nhds hx) fun _ ↦ velocityAtScale_eq_baseComponents H v upper B index n)
    .rfl ..).self_of_nhds i]
  convert graphResidual_scaled_viscosity (cylinderPullback hQ _ _) (by positivity) hs.2.2.1 ((contDiffOn_piLp _).1 $ velocityComponents_smooth $ velocity_smooth H v upper B) ((pressure_smooth H v upper B).comp cartesianCylinder_smooth.contDiffOn fun _ ↦ id) hx hx.1.ne' i using 4
  · simp [velocityAtScale, velocityComponents, components, physicalPoint]
  · rw [← rpow_mul_natCast hQ.le, mul_comm $ A _]
    rfl
  have key {Q} (hQ : 0 < Q) {h} k f {S} {x : MeanPoint} (hx : 0 < x.1.1)
      (he : f n =ᶠ[𝓝 x] fun y ↦ Q ^ (2 * A h) * S (bandProfile h Q y.1)) (hS : DfAt S $ bandProfile h Q x.1) :
      (context H v upper B index).operators.radialDiv k f n x =
        Q ^ (2 * A h + 1 / 2) * radialDivergence k S (bandProfile h Q x.1) := by
    simp [radialDiv, dr, graphDerivative, he.fderiv_eq, he.self_of_nhds, (show HasFDerivAt (fun y ↦ Q ^ (2 * A h) * S (bandProfile h Q y.1)) _ x from (hS.hasFDerivAt.comp x
      ((bandProfile_hasFDerivAt _ _ _).comp x parameterProjection.hasFDerivAt)).const_mul _).fderiv,
      CommonBaseContext.context, operators, graphOperators, invRadius, Prod.mk_zero_zero, -one_div]
    rw [radialDivergence, show sqrt (2 * (bandProfile h Q x.1).2.1) = sqrt Q * x.1.1 by
        simp [hx.le]; field_simp, rpow_add hQ, ← sqrt_eq_rpow]
    unfold SimilarityProfile.partialS
    have := (fderiv ℝ S $ bandProfile h Q x.1).map_smul (Q * x.1.1) (0, 1, 0)
    simp at this
    field_simp
    rw [sq_sqrt hQ.le, this]
    ring
  have ht := physicalPoint_time (h := F.h) hQ hx.2
  have hS k := (physicalProfile_smoothAt (p := bandProfile F.h (Q n) x.1.1) (scales_strictMono H v upper B)
      F.h_pos F.h_lt_half (bundleComponent_smooth
        (coefficients_smooth H v) W.norm k)
      (-A F.h - 1 / 2) ht).diffAt
  have hU := continuousAt_const.eventually_lt continuous_fst.fst.continuousAt hx.1
  erw [physical_graphResidual
      (contDiffAt_infty.1 ((velocity_smooth H v upper B).contDiffAt_open past_isOpen ⟨ht, trivial⟩) 2)
      (((pressure_smooth H v upper B).contDiffAt_open past_isOpen ⟨ht, trivial⟩).diffAt), residual_identity H v upper B $ physicalPoint _ _ x, map_add, tangentialStressForce_components]
  fin_cases i <;>
  simp [virtualDivergence, *, mul_pow, sq_sqrt hQ.le, baseStressTheta, baseStressAxial, baseError, errorAtScale, mul_add, physicalPoint,
    key hQ 2 (context H v upper B index).virtualTheta hx.1 (hU.mono fun _ ↦ congrArg Prod.fst ∘ virtualStress_eq_raw H v upper B n) $ hS 3,
    key hQ 1 (context H v upper B index).virtualAxial hx.1 (hU.mono fun _ ↦ congrArg Prod.snd ∘ virtualStress_eq_raw H v upper B n) $ hS 4]
  all_goals simp [hx.1, hQ]
theorem baseError_angular_continuous n {x} (hx : 0 < x.1.2.1) i :
    Continuous fun theta ↦ baseError H v upper B n (x, theta) i :=
  continuous_iff_continuousAt.mpr fun _ ↦ ((errorAtScale_smooth H v upper B (Q_pos n) i).contDiffAt
    $ (isOpen_lt continuous_const $ by fun_prop).mem_nhds hx).continuousAt.comp $ by fun_prop
def errorState : State MeanPoint where
  mean := ⟨0, 0, 0⟩
  pressure := 0
  oscillation := 0
  oscillatoryPressure := 0
  errors := ⟨baseError H v upper B, 0, 0⟩
theorem errorState_band (U : Set MeanPoint) n m k :
    StateOn U (bandChartEquiv F.h n m k)
      (bandVelocityScale F.h n m) (bandScale n m)
      (errorState H v upper B) (errorState H v upper B) n m := by
  repeat' constructor <;> simp [errorState, ScaledOn, State.errGauss, State.errAlias, State.errBase, baseError, errorAtScale, ↓show ∀ x θ, physicalPoint F.h (Q m) (bandChartEquiv F.h n m k x, θ) = physicalPoint F.h (Q n) (x, θ) from fun x θ ↦ congrArg cartesianCylinder $ bandCylinder_change (Q_pos m) _ (x, θ), ← mul_assoc, weight_source (Q_pos n) (Q_pos m), sourceWeight, ratioPower_rescale (Q_pos m), -one_div]
end ActualBaseResidual

-- === NavierStokes.RankStateCoherence ===
namespace RankStateCoherence
open GaugeStateCoherence CorrectionState.State MeanChartCompatibility MeanRankUpdate TemporalStateCoherence StateMomentBalances
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {l c : ℝ} {n nr}
structure RankOn (V : Set S) (P : S → S) (l c : ℝ)
    (r : RankData S) (n nr : ℕ) : Prop where
  length : ∀ s ∈ V, r.length n s = l⁻¹ * r.length nr (P s)
  velocity : ∀ s ∈ V, r.velocity n s = c * r.velocity nr (P s)
  coefficient : ∀ s ∈ V, r.coefficient n s = r.coefficient nr (P s)
def rankAddedState g r
    axial C
    (u : State $ PressureStream.Lift S) :=
  u.addIncrement (rankIncrementState g r axial C u) 0 0 0 ExcludedErrors.zero
variable {coord : ℝ} {R : LocalSignedRequest.SlowRegion coord}
    (hl : 0 < l) (hc : c ≠ 0) (P : EquivR Plane Plane) (k : ℕ)
    {V} (hV : IsOpen V) (hmap : MapsTo P V R.carrier)
    {C Cr : Context $ MeanPoint} {u ur : State MeanPoint}
    (H : StateOn (slowDomain V) (chartEquiv hl.ne' P k) c l u ur n nr)
    (G : ContextOn (slowDomain V) (chartEquiv hl.ne' P k) c l C Cr n nr)
    {r : RankData Plane} (K : RankOn V P l c r n nr) {g gr : GaugeData Plane}
    (J : GaugeOn V l P.toContinuousLinearMap k g gr n nr)
    (F : RankGeometry gr r R.carrier Cr ur)
    (HP : PrimitiveData R gr.inner gr.outer Cr ur)
include hl hc hV hmap H G K J F HP
theorem rankFields_on :
    ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) c
      (slowLift $ rankAngular r C u n) (slowLift $ rankAngular r Cr ur nr) ∧
    ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) (c/l)
      (rankPotential g r C u n) (rankPotential gr r Cr ur nr) := by
  have values t s (hs : s ∈ V) ch : rankField r C u n ch (t, s) = c * rankField r Cr ur nr ch (l * t, P s) := by
    have hd : debt C u n s = scaleDebt l⁻¹ c (debt Cr ur nr $ P s) := by
      have sourceMoment_on {w f G} (hX : GaugeMomentBalances.MovingField R gr.inner gr.outer G) (he : ScaledOn (slowDomain V) (chartEquiv hl.ne' P k) w f $ G nr) m :
          sourceMoment m f s =
            w/l^(m+1) * sourceMoment m (G nr) (P s) := by
        have hp := hX.periodic nr
        rw [show sourceMoment m f s = sourceMoment m (coverPull l P.toContinuousLinearMap k w (freezeSlow (P s) $ G nr)) s from
            liftedPressureMass_fiberLocal _ _ s (fun R Y ↦ congrArg (R^m * ·) $ by bound) 0 0,
          sourceMoment_coverPull hl P.toContinuousLinearMap k m w (freezeSlow_contDiff (hmap hs) $ hX.smooth nr) $ by
              intro R t Y j
              bound]
        rfl
      have hm m (f : ℕ → MeanPoint → ℝ) n t : radialMoment m f n t = sourceMoment m (f n) t := rfl
      simp [debt, pressureDefect, thetaDefect, axialDefect, hm, scaleDebt, sourceMoment_on (HP.source F.primitive_inner_pos) $ H.gr G (slowDomain_open hV) hl.ne', sourceMoment_on (HP.angular_flux F.primitive_inner_pos).axial $ (G.base.thetaAxial H.mean).add $ H.covariance 2 1, sourceMoment_on (HP.axial_flux F.primitive_inner_pos).axial $ (G.base.axialAxial H.mean).add $ H.covariance 2 2, thetaAxialFlux, axialAxialFlux]
      grind
    unfold rankField
    rw [K.length s hs, K.velocity s hs, K.coefficient s hs]
    have := increment_scale (inv_ne_zero hl.ne') hc (F.length_pos nr _ $ hmap hs).ne' (F.velocity_ne nr _ $ hmap hs) r.lambda (r.coefficient nr $ P s) r.inner r.outer (debt Cr ur nr $ P s) $ l * t
    have := hl.ne'
    aesop
  use fun z hz ↦ values _ _ hz _
  have he := streamPotential_on (fr := slowLift $ rankDesiredAxial r Cr ur nr) hl P k (F.primitive_inner_pos.trans_eq J.inner) g.inner_lt_outer (J.exponent ▸ F.exponent_pos)
    _ _ J.frequency _ _
    J.positive J.length fun z hz ↦ values _ _ hz _
  unfold rankPotential
  rw [streamPotential_congr_profile J.exponent J.inner J.outer
    (gr.frequency nr) (gr.length nr) gr.radialDirection]
  simpa
theorem rankStageState_on axial axialr (ha : (P.toContinuousLinearMap.prodMap $ TemporalMeanUpdate.coverMap k)
        (C.epsilon n • axial) = l • (Cr.epsilon nr • axialr)) (hf : SmOn ((rankAddedState gr r axialr Cr ur).gr Cr nr) $ slowDomain R.carrier) (hp : PeriodicOn R.carrier $ (rankAddedState gr r axialr Cr ur).gr Cr nr) :
    StateOn (slowDomain V) (chartEquiv hl.ne' P k) c l
      (rankStageState g r axial C u)
      (rankStageState gr r axialr Cr ur) n nr := reconstructState_on hl hV hmap (J.inner ▸ F.primitive_inner_pos) (J.exponent ▸ F.exponent_pos) J (by
        obtain ⟨hang, hpot⟩ := rankFields_on hl hc P k hV hmap H G K J F HP
        refine ⟨H.mean.updated ⟨(streamBeta_on hl P k _ _ ha hV hpot).reweight $ by field_simp, hang, by
            simpa [rankIncrementState, J.exponent] using
              (streamGamma_on hl P k _ _ J.frequency hV hpot).reweight $ by field_simp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals cases H
        all_goals simp [addIncrement, ExcludedErrors.add, ExcludedErrors.zero] at *
        all_goals assumption) G hf hp
end RankStateCoherence

-- === NavierStokes.CrossBasedMeanComposition ===
namespace CrossBasedMeanComposition
open SignedMeanGain LabelSumBounds MovingField StateMomentBalances GaugeMomentBalances LocalSignedRequest WeightedJets MeanIncrementBounds.Operators
variable (G : Geometry)
theorem signed_mean_gain_of_cross_defects
    {f : SignedFamily G.strip P (1 / 2) (17 / 25)
      (1 / 2 + σ - κ) $ 1 + σ - 2 * κ} (a)
    (H : PrimitiveData G.region G.pa G.pb c u) (Ho : c.operators = G.operators)
    (hfix : reconstructState G.gauge c u = u)
    (hmth : ∀ n s, s ∈ G.carrier → radialMoment 2 u.meanAng n s = 0)
    (hmz : ∀ n s, s ∈ G.carrier → radialMoment 1 u.meanAx n s = 0)
    (he : covarianceIncrement u.oscillation w = incrementTensor f a)
    (hsig : 1 / 5 ≤ σ) (hksmall : κ ≤ 1 / 100000)
    (ho : OperatorBounds G.strip G.operators κ)
    (hX : ∀ i j, SignedMeanGain.MovingField G $ covarianceIncrement u.oscillation w i j)
    (hS : ∀ i j, SignedMeanGain.MovingField G $ crossTensor f a i j)
    (hth : MeanClass G.strip (1 + σ - κ) $ u.thetaResidual c)
    (hz : MeanClass G.strip (1 + σ - κ) $ u.axialResidual c)
    (hd : ∀ i, UnweightedClass G.slowStrip (1 + σ - κ) fun n x ↦ debt c u n x i)
    (N) (htail : ∀ n, N ≤ n → ∀ x ∈ G.strip.domain, ∀ i,
      meanBar (crossTensor f a 0 i.succ) n x = requestedStress G.patch G.coord c u n x i) :
    let v := waveStage G.gauge c u w q gaussian
    CorrectionStep.WaveStageGain G c u v (1 + σ - 2 * κ) ∧
    MeanClass G.strip (1 + σ + 17 / 100) (meanBar $ v.thetaResidual c) ∧
    MeanClass G.strip (1 + σ + 17 / 100) (meanBar $ v.axialResidual c) := by
  intro v
  have gA := G.a_pos
  have gR := G.region.isOpen
  have gT := G.strip_subset
  have gD := G.domain_open
  have gL := G.length_eq
  have gI := G.inner_pos
  have gS := G.strip.isOpen_domain
  have Hth := H.theta gA
  have Hu : PrimitiveData G.region G.gauge.radial.inner G.gauge.radial.outer c u := G.inner_eq ▸ G.outer_eq ▸ H
  have hfixp := congrArg State.pressure hfix
  have Hup := Hu.pressure gI G.exponent_pos gL hfixp
  have Hz := H.axial gA $ by simpa only [G.inner_eq, G.outer_eq] using Hup
  have Hb := smoothTriple_mono H.base.smooth fun _ hx ↦ ⟨G.strip_radius_pos hx, gT hx⟩
  have Hm := smoothTriple_mono H.mean.regular.smooth gT
  have Hc i j n := ((H.covariance i j).smooth n).mono gT
  have hf := Hu.source gI
  have hpcs : SmoothOn _ $ pressureChange G.gauge c u w q gaussian :=
    fun n ↦ (((Hu.waveStage G.gauge w q gaussian fun i j ↦ G.inner_eq ▸ G.outer_eq ▸ hX i j).pressure gI G.exponent_pos gL rfl).smooth n).sub $ Hup.smooth n
  obtain ⟨hXi, hEi⟩ := signed_tensor_bounds hsig hksmall f a
  have hA := he ▸ hXi
  have hW i j := (hA i j).smooth
  have hg := CorrectionStep.waveStage_mean_gain G c u w q gaussian H hfixp (Ho ▸ ho) hth hz hd hX hA
  rw [sub_sub, ← two_mul] at hg
  have hlift i := lift_slow_jets G.strip gR gT $ hd i
  obtain ⟨r1, r2, _, ha, _, _, hq0, hl, hr, _⟩ := qLength_reference_bounds G.region gA G.patch.a_lt_b
  have hL {X} (h : MovingField G X) : LocalShell r1 r2 G.carrier X := ⟨h.smooth, (h.containing hl hr).supported⟩
  have key Y {e F X Rm x} (he : e = 2 ∨ e = 1) (hF : MovingField G F) (hX : MovingField G X) (hD : SmoothOn G.strip.domain $ meanBar X - physicalSigma G e F) (hRm : SmoothOn G.domain Rm) (hA : Agree G.strip.domain Y $ F + G.operators.radialDiv e X + Rm) n (hx : x ∈ G.strip.domain) : meanBar Y n x = removedBump G e F n x + G.operators.radialDiv e (meanBar X - physicalSigma G e F) n x + meanBar Rm n x := by
    have hrX := ((hL hX).radialDiv ha gR G.local_operators e).smooth
    have hP : SmoothOn _ $ physicalSigma G e F := fun n ↦ physicalBarSigma_contDiffOn e (hF.smooth n) $ movingSupport hF n
    have hx' := gT hx
    have hG := (((hP n).contDiffAt_open gD (x := (x.parameter, 0)) hx').diffAt).comp x.parameter (f := fun y ↦ (y, 0)) $ by fun_prop
    have hL : HasFDerivAt (physicalSigma G e F n) _ x := hG.hasFDerivAt.comp x hasFDerivAt_fst
    have h2 := (hG.hasFDerivAt.comp_hasDerivAt _ $ (hasDerivAt_id' _).prodMk $ hasDerivAt_const x.1.1 x.slowPair).deriv
    have h3 := physicalBarSigma_divergence (hF.smooth n) (movingSupport hF n) hx' (G.strip_radius_pos hx) he
    rw [G.average_congr hA n hx, meanBar_add_on (hF.smooth.add hrX) hRm n hx', meanBar_add_on hF.smooth hrX n hx', meanBar_radialDiv_on gR rfl (fun _ _ _ ↦ rfl) hX.smooth hX.periodic e n hx', ]
    nth_rw 1 [← add_sub_cancel (physicalSigma G e F) (meanBar X)]
    rw [G.operators.radialDiv_add gS e (fun n ↦ (hP n).mono gT) hD n hx]
    simp [radialDiv, dr, graphDerivative, hL.fderiv, comp_def, Geometry.operators, nativeOperators, graphOperators, invRadius, Prod.mk_zero_zero, physicalSigma, IntegratedMeanBalances.radialDivergence, removedBump, SignedStressPrimitive.physicalAdjusted, MeanMomentBounds.liftedTorusAverage, div_eq_mul_inv] at h2 h3 ⊢
    linarith
  obtain ⟨Av, Ar, Az, As⟩ := H.angular_flux gA
  open SignedStressPrimitive PressureStream Class in
  have hb e F {D : ℕ → _ → ℝ} {α} (hc : UnweightedClass G.strip α fun n x ↦ D n x.slowPair) (hm : ∀ n s, s ∈ G.carrier → radialMoment e F n s = G.epsilon n * fderiv ℝ (D n) s G.axial) : MeanClass _ (0 + α + 1) $ removedBump G e F :=
    class_congr ((mul_coefficient (meanClass_divideRadiusPow_moving
        (moving_radialCoefficient 1
          (density_contDiff _) G.patch.a_lt_left G.patch.right_lt_b $ rho_support ..) e) $ hc.directional ((0, G.axial), 0)).band_smul $
      bandBound_rpow _ 1) fun n x hx ↦ by
      simp [removedBump, physicalBump, physicalDensity, (show HasFDerivAt (D n ·.slowPair) _ x from (((hc.smooth n).contDiffAt_open gS hx).comp x.1.2 ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)).diffAt.hasFDerivAt.comp x hasFDerivAt_fst.snd).fderiv]
      erw [← state_radialMoment_eq, hm n _ hx.1]
      ring!
  have hbth :=
    hb 2 (u.thetaResidual c) (hlift 1) fun n s hs ↦ by
      erw [State.thetaResidual, thetaResidual, Ho]
      exact local_moment ha gR _ _ _ _ _ _ ⟨Av.containing hl hr, Ar.containing hl hr, Az.containing hl hr, As.containing hl hr⟩ (by simp) hmth n hs
  obtain ⟨Kv, Kr, Kz, Ks⟩ := Hu.axial_flux gI
  rw [← G.inner_eq] at hl
  rw [← G.outer_eq] at hr
  have e1 := Kz.containing hl hr
  have e2 := Hup.containing hl hr
  have hbz :=
    hb 1 (u.axialResidual c) ((hlift 2).add $ by have hc := (pressureCoefficient_unweighted _ _ _ _ _ gL).mul (hlift 0); simp at hc; exact hc) fun n s hs ↦ by
      erw [State.axialResidual, axialResidual, Ho, ← (show radialMoment 1 (axialAxialFlux c u + u.pressure) n =ᶠ[𝓝 s] axialDebtPotential G.gauge c u n by
          filter_upwards [gR.mem_nhds hs] with q hq
          rw [barMoment_add_on e1 e2 1 n hq, show radialMoment 1 u.pressure n q = -2⁻¹ * radialMoment 2 (u.gr c) n q + pressureCoefficient G.gauge n q * pressureDefect c u n q by
            rw [← hfixp, state_radialMoment_eq, state_radialMoment_eq]
            simpa [reconstructState, averaged, IntegratedMeanBalances.radialMoment, pressureCoefficient, pressureDefect, radialMoment] using moving_pressure_moment (M := G.radial.frequency n) gI G.inner_lt_outer G.exponent_pos (G.gauge.length n) G.radial.radialDirection (hf.smooth n) (gL n ▸ hf.supported n) (hf.periodic n) hq $ gL n ▸ hq0 q hq]
          simp [axialDebtPotential, axialDefect, axialAxialFlux]
          ring).fderiv_eq]
      exact local_moment ha gR _ _ _ _ _ _ ⟨Kv.containing hl hr, Kr.containing hl hr, e1.add e2, Ks.containing hl hr⟩ (by simp) hmz n hs
  have hEc i j : MovingField G $ remainderTensor f a i j :=
    (he ▸ hX i j).sub $ hS i j
  have hSi : TensorClass G.strip (1 + σ - κ) $ crossTensor f a := fun i j ↦
    eq_sub_of_add_eq (incrementTensor_split f a).symm ▸ sub (hXi i j) ((hEi i j).mono_exponent $ by linarith [ho.kappa_nonneg])
  have hDth : MeanClass _ (1 + σ + 17 / 100 + κ) $ meanBar _ - physicalSigma G 2 _ := MemClass.of_finite_bands (sub (G.average_mem (hS 0 1).smooth $ hSi 0 1) $ meanClass_physicalBarSigma 2 Hth.smooth (movingSupport Hth) hth) N $ fun n hn x hx ↦ sub_eq_zero.2 $ htail n hn x hx 0
  have hDz : MeanClass _ (1 + σ + 17 / 100 + κ) $ meanBar _ - physicalSigma G 1 _ := MemClass.of_finite_bands (sub (G.average_mem (hS 0 2).smooth $ hSi 0 2) $ meanClass_physicalBarSigma 1 Hz.smooth (movingSupport Hz) hz) N $ fun n hn x hx ↦ sub_eq_zero.2 $ htail n hn x hx 1
  have hR e j := (((hL $ hEc 0 j).radialDiv ha gR G.local_operators e).add $ (hL $ hEc 2 j).dz gR G.operators).add $ (hL $ hS 2 j).dz gR G.operators
  have hsplit e j n {x} (hx : x ∈ G.domain) := And.intro (G.operators.radialDiv_add gD e (hS 0 j).smooth (hEc 0 j).smooth n hx) (G.operators.dz_add gD (hS 2 j).smooth (hEc 2 j).smooth n hx)
  have h1 := (hR 2 1).smooth
  have h2 := (hR 1 2).smooth.add $ hpcs.dz gD G.operators
  refine ⟨hg, class_congr (.mono_exponent (((hbth.mono_exponent $ by linarith).add $ G.average_mem h1 $ (thetaCovarianceChange_mem ho hEi).add $ (ho.dz $ hSi 2 1).mono_exponent $ by linarith).add $ ho.radialDiv hDth 2) (by linarith)) ?_, class_congr (.mono_exponent (((hbz.mono_exponent $ by linarith).add $ G.average_mem h2 $ ((axialCovarianceChange_mem ho hEi).add $ (ho.dz $ hSi 2 2).mono_exponent $ by linarith).add $ (ho.dz hg.pressure).mono_exponent $ by linarith).add $ ho.radialDiv hDz 1) (by linarith)) ?_⟩
  · intro n x hx
    linarith [key (v.thetaResidual c) (by simp) Hth (hS 0 1) hDth.smooth h1 (fun n x hx ↦ by
      have hh := waveStage_theta_change gS G.gauge q gaussian Hb Hm Hc hW n hx
      simp [thetaCovarianceChange, Ho, he, incrementTensor_split, hsplit 2 1 n (gT hx)] at hh ⊢
      linarith) n hx]
  intro n x hx
  linarith [key (v.axialResidual c) (by simp) Hz (hS 0 2) hDz.smooth h2 (fun n x hx ↦ by
    have hh := waveStage_axial_change gS G.gauge c u w q gaussian Hb Hm Hc hW (fun n ↦ (Hup.smooth n).mono gT) (fun n ↦ (hpcs n).mono gT) n hx
    simp [axialCovarianceChange, Ho, he, incrementTensor_split, hsplit 1 2 n (gT hx)] at hh ⊢
    linarith) n hx]
end CrossBasedMeanComposition

-- === NavierStokes.ActualInitialCoherence ===
def ActualInitialization.axial : Plane × Plane := ((0, 1), 0)

namespace ActualInitialCoherence
open CorrectionInitialization.CommonWindow GaugeStateCoherence CorrectionInitialization.ActualPrimary CoordinateAlgebra SlowBorelBase MeanStageRegularity PhysicalParticularWave ActualPrimaryCovariance CommonBaseContext PrimaryTargetBounds RankStateCoherence Real SimilarityHomogeneity TemporalStateCoherence ActualBaseResidual BaseChartJets ChartScales CorrectionInitialization CorrectionInitialization.GaugeInitialization ActualInitialization ExcludedErrors State ReservedPatches SimilarityCoordinates BaseRankPatch MeanRankUpdate Pi FinalSlowBase TorusAverages LocalSignedRequest NominalConeAssembly EntranceAlignedBase Finset Prod PhysicalResidualBridge
variable (B N0)
export ActualPrimaryCoherence.InitialBlocks
  (primaryBlock gaussianBlock primaryBlock_represents gaussianBlock_represents angularMode_ne_zero)
def baseError B :=
  ActualBaseResidual.baseError certificate modulation upper B
def seed : State MeanPoint where
  mean := ⟨0, 0, 0⟩
  pressure := 0
  oscillation := LabelSumBounds.fieldSum (activeLabels standardRegion B N0) fun l ↦ chartVelocity standardRegion l.2 l.1
  oscillatoryPressure := fun n x ↦ ∑ l ∈ activeLabels standardRegion B N0 n, chartPressure l.2 l.1 n x
  errors := ⟨baseError B, LabelSumBounds.fieldSum (activeLabels standardRegion B N0) fun l ↦ chartExcluded l.2 l.1, 0⟩
def primary : State MeanPoint :=
  reconstructState commonGauge (commonContext B) $ seed B N0
def temporal : State MeanPoint :=
  temporalStageState commonGauge h (index h) axial (commonContext B) $ primary B N0
def ranked : State MeanPoint :=
  rankStageState commonGauge rankData axial (commonContext B) $ temporal B N0
def initialized : State MeanPoint :=
  retainPressureAlias commonGauge (commonContext B) $ ranked B N0
theorem initialized_fields :
    (initialized B N0).oscillation = (seed B N0).oscillation ∧
    (initialized B N0).oscillatoryPressure = (seed B N0).oscillatoryPressure ∧
    (initialized B N0).errBase = baseError B ∧
    (initialized B N0).errGauss = (seed B N0).errGauss ∧
    (initialized B N0).errAlias =
      temporalAliasState commonGauge h (index h) (commonContext B) (primary B N0) +
        pressureAliasState commonGauge (commonContext B) (ranked B N0) := by
  unfold initialized ranked temporal primary seed retainPressureAlias rankStageState temporalStageState reconstructState addIncrement
  simp [add, zero]
theorem initialized_alias_lift :
    (initialized B N0).errAlias = fun n z ↦ CorrectionStep.aliasSlice (initialized B N0) n z.1 := rfl
theorem initialized_aliasSlice :
    CorrectionStep.aliasSlice (initialized B N0) =
      (fun n z ↦ temporalAliasState commonGauge h (index h) (commonContext B) (primary B N0) n (z, 0)) +
      (fun n z ↦ pressureAliasState commonGauge (commonContext B) (ranked B N0) n (z, 0)) := by
  funext n z
  exact congrFun₂ (initialized_fields B N0).2.2.2.2 n (z, 0)
theorem initialized_mean :
    (initialized B N0).mean = updated
      (temporalIncrementState commonGauge h (index h) axial (commonContext B) $ primary B N0)
      (rankIncrementState commonGauge rankData axial (commonContext B) $ temporal B N0) :=
  by
    change updated (updated ⟨0, 0, 0⟩ _) _ = _
    simp [updated]
theorem commonGauge_eq_similarity :
    commonGauge = similarityGauge h (radialExponent h) 1 (radii_ordered nominal) (CommonWindow.index h) := by
  unfold similarityGauge MeanChartCompatibility.radialFrequency
  aesop
variable {V : Set Plane}
theorem context_band B (htime : ∀ s ∈ V, 0 < s.1) n m k (hi : CommonWindow.index h n + k = CommonWindow.index h m) :
    ContextOn (slowDomain V) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (commonContext B) (commonContext B) n m := by
  set e := bandChartEquiv h n m k
  have hn := Q_pos n
  have hm := Q_pos m
  have hP x : physicalPoint h m (e x) = physicalPoint h n x := bandCylinder_change hm h (x, 0)
  have context_stress_band x :
      virtualStress certificate modulation upper B n x =
        (bandVelocityScale h n m * bandVelocityScale h n m) •
          virtualStress certificate modulation upper B m (e x) := by
    have hp : bandProfile h (Q m) (e x).1 = bandProfile h (Q n) x.1 :=
      (bandPoint_profile hm.le _).symm.trans $
        (congrArg AxisymmetricFields.profilePoint.uncurry $ hP x).trans
          (bandPoint_profile hn.le _)
    simp [virtualStress, show 0 < (e x).radialCoord ↔ _ from mul_pos_iff_of_pos_left (bandScale_pos n m)]
    split_ifs
    all_goals simp only [rawStress, hp, smul_smul, bandPressure_rescale]
  have hb {x} (hx : x ∈ slowDomain V) : normalizedCoordinates h (e x).1 = scaleMap (Q n / Q m) (normalizedCoordinates h x.1) := by
    simp only [normalizedCoordinates_eq]
    exact Prod.ext (chartQ_transition hpos hhalf hn hm $ htime _ hx) $ chartInner_transition hpos hhalf hn hm $ htime _ hx
  have hax x (hx : x ∈ slowDomain V) : bandVelocityScale h n m * axialFactor h (e x).1 = axialFactor h x.1 := by
    have hr := div_pos hn hm
    simp only [axialFactor, hb hx, scaleMap_apply,
      mul_rpow hr.le (normalizedCoordinates_q_pos hpos hhalf $ htime _ hx).le, bandVelocityScale_div, ← mul_assoc, ← rpow_add hr]
    simp
  let G j := commonGraph (Q j) h (index h j)
  have pull {f : ScaledGraph → WavePoint → WavePoint} {c : ℝ}
      (ht : ∀ z, cylinderChange h hn hm k (f (G n) z) = c • f (G m) (cylinderChange h hn hm k z))
      x (_ : x ∈ slowDomain V) : e (f (G n) (x, 0)).1 = c • (f (G m) (e x, 0)).1 :=
    congrArg fst $ ht (x, 0)
  exact ⟨⟨pull (hi ▸ cylinderChange_radial hn hm h _ k :),
    pull $ cylinderChange_axial hn hm h _ k,
    pull $ clock_eq_velocity_radial hn hm h ▸ (hi ▸ cylinderChange_temporal hn hm h _ k :),
    fun _ _ ↦ rfl, by rw [mul_comm]; exact ratioPower_balance hn hm _ _⟩, ⟨fun x _ ↦ by
      change Q n ^ A h * _ = _ * (_ * _)
      rw [hP, ← mul_assoc, bandVelocityScale, velocityWeight, ratioPower_rescale hm],
      fun x hx ↦ by
          change _ * frequency .. = _ * (_ * frequency ..)
          by_cases hR : x.1.1 = 0
          all_goals simp [frequency, frequencyFactor, ↓hb hx, ↓← hax x hx, e, hR]
          field_simp [(ratioPower_pos hn hm _).ne'],
      fun x hx ↦ by
          change axialFactor _ _ * _ = _ * (axialFactor _ _ * _)
          simp [hb hx, scaleMap_apply, ← mul_assoc, mul_div_cancel₀ _ hm.ne', hax x hx]⟩,
    fun x _ ↦ congrArg fst $ context_stress_band x, fun x _ ↦ congrArg snd $ context_stress_band x⟩
theorem rank_geometry_of_primitive {B u} (H : PrimitiveData standardRegion commonGauge.inner commonGauge.outer (commonContext B) u) :
    RankGeometry commonGauge rankData standardRegion.carrier (commonContext B) u :=
  have hr := leftRadius_pos nominal
  have hh := mul_pos two_pos hpos
  have hh1 := (lt_div_iff₀' two_pos).mp hhalf
  have ht := standardRegion.time_pos
  have hl := (rankLength_pos hpos hhalf $ ht · ·)
  have := radii_ordered nominal
  have hs := (H.source hr).radialMoment_smooth hr this
  ⟨hr, radialExponent_pos hpos.le, outgoing.lam_pos, hr.trans active_left_before_rank,
    rank_radii_ordered,
    fun _ x _ ↦ (div_pos (radialAmplitude_pos _ _ 0) $ by positivity).ne', fun _ ↦ hl,
    fun _ x hx ↦ (rpow_pos_of_pos (rankScale_pos hpos hhalf $ ht x hx) _).ne',
    fun _ s hs ↦ (contDiffAt_const.div (contDiffAt_const.add $ (coordinateEta_smooth hh hh1 $ ht s hs).pow 2) $ by positivity).contDiffWithinAt, fun _ ↦ (qLength_contDiffOn hh hh1).mono ht, fun _ s hs ↦ ((coordinateQ_smooth hh hh1 $ ht s hs).rpow_const_of_ne (rankScale_pos hpos hhalf $ ht s hs).ne').contDiffWithinAt, fun n ↦ contDiffOn_pi.2 fun i ↦ by
      fin_cases i
      exact hs 0 n
      exact (H.angular_flux hr).axial.radialMoment_smooth hr this 2 n
      exact ((H.axial_flux hr).axial.radialMoment_smooth hr this 1 n).sub $ contDiffOn_const.mul $ hs 2 n,
    fun _ ↦ hl, fun _ x hx ↦ mul_le_mul_of_nonneg_left active_left_before_rank.le (hl x hx).le,
    fun _ x hx ↦ mul_le_mul_of_nonneg_left rank_before_active_right.le (hl x hx).le,
    fun _ x hx _ hR ↦ (rank_fields _ _ _ _ _ (ht x hx) hR).1,
    fun _ x hx _ hR ↦ (rank_fields _ _ _ _ _ (ht x hx) hR).2⟩
theorem ranked_primitive_of_seed (H : PrimitiveData standardRegion commonGauge.inner commonGauge.outer (commonContext B) $ seed B N0) :
    PrimitiveData standardRegion commonGauge.inner commonGauge.outer
      (commonContext B) $ ranked B N0 :=
  have ht := temporalStage_primitive (u := primary B N0) { H with } (leftRadius_pos nominal)
      (radialExponent_pos outgoing.h_nonneg) commonGauge_length rfl ..
  rankStage_primitive ht (rank_geometry_of_primitive ht) commonGauge_length _
abbrev overlap := bandOverlap h standardRegion.carrier
theorem overlap_open n m : IsOpen $ overlap n m :=
  bandOverlap_open standardRegion.isOpen
abbrev StateBand n m k (u : State MeanPoint) :=
  StateOn (slowDomain $ overlap n m) (bandChartEquiv h n m k)
    (bandVelocityScale h n m) (bandScale n m) u u n m
section
variable {n m k : ℕ}
theorem overlap_map : MapsTo (bandSlowEquiv h n m) (overlap n m) standardRegion.carrier :=
  fun _ ↦ And.right
theorem context_on_overlap B (hi : index h n + k = index h m) :
    ContextOn (slowDomain $ overlap n m) (bandChartEquiv h n m k)
      (bandVelocityScale h n m) (bandScale n m) (commonContext B) (commonContext B) n m :=
  context_band B (standardRegion.time_pos · ·.1) n m k hi
theorem gauge_on_overlap (hi : index h n + k = index h m) :
    GaugeOn (overlap n m) (bandScale n m) (bandSlowEquiv h n m).toContinuousLinearMap k
      commonGauge commonGauge n m :=
  ⟨rfl, rfl, rfl, (lpos standardRegion · ·.1),
    (qLength_bandSlowEquiv hpos hhalf n m $ standardRegion.time_pos · ·.1), by
    unfold commonGauge reconstruction GaugeData.frequency radialFrequency
    simp [halfPower_rpow, Q_pos, ← hi, ← ratioPower_rescale (Q_pos m) (Q := Q n)]
    erw [coverPower_radial]
    module⟩
theorem rank_on_overlap n m :
    RankOn (overlap n m) (bandSlowEquiv h n m) (bandScale n m)
      (bandVelocityScale h n m) rankData n m := by
  have hQ := div_pos (Q_pos n) $ Q_pos m
  constructor
  all_goals rintro s ⟨⟨ht⟩⟩
  · exact (eq_inv_mul_iff_mul_eq₀ (bandScale_pos n m).ne').2 (qLength_bandSlowEquiv hpos hhalf n m ht).symm
  · rw [bandVelocityScale_div, bandSlowEquiv_apply]
    change coordinateQ _ s ^ _ = _ * coordinateQ _ _ ^ _
    rw [coordinateQ_scale_h hpos hhalf hQ ht, mul_rpow hQ.le]
    simp [← mul_assoc, ← rpow_add hQ]
    exact (rankScale_pos hpos hhalf ht).le
  · rw [bandSlowEquiv_apply]
    exact congrArg (shapedAmplitude _) (coordinateEta_scale_h hpos hhalf hQ ht).symm
variable {B : ℕ} {u : State MeanPoint} (hi : index h n + k = index h m)
  (H : PrimitiveData standardRegion commonGauge.inner commonGauge.outer (commonContext B) u)
  (HS : StateBand n m k u)
include hi H HS
theorem reconstruct_on_overlap : StateBand n m k $ reconstructState commonGauge (commonContext B) u :=
  have hr := H.source $ leftRadius_pos nominal
  reconstructState_on (bandScale_pos n m) (overlap_open n m) overlap_map
    (leftRadius_pos nominal) (radialExponent_pos outgoing.h_nonneg)
    (gauge_on_overlap hi) HS (context_on_overlap B hi) (hr.smooth m) $ hr.periodic m
theorem pressureAlias_on_overlap :
    ∀ x ∈ slowDomain (overlap n m), ∀ θ i,
      pressureAliasState commonGauge (commonContext B) u n (x, θ) i =
        (bandVelocityScale h n m * bandVelocityScale h n m * bandScale n m) *
          pressureAliasState commonGauge (commonContext B) u m (bandChartEquiv h n m k x, θ) i :=
  have hr := H.source $ leftRadius_pos nominal
  pressureAliasState_on (bandScale_pos n m) (overlap_open n m) overlap_map
    (leftRadius_pos nominal) (radialExponent_pos outgoing.h_nonneg)
    (gauge_on_overlap hi) HS (context_on_overlap B hi) (hr.smooth m) $ hr.periodic m
theorem temporal_on_overlap_of_primitive
    (hfixed : (reconstructState commonGauge (commonContext B) u).pressure = u.pressure) :
    StateBand n m k (temporalStageState commonGauge h (index h) ((0,1),0) (commonContext B) u) := by
  let ha := leftRadius_pos nominal
  let hd := radialExponent_pos outgoing.h_nonneg
  have hth := H.theta ha
  have hz := H.axial_reconstructed ha hd commonGauge_length hfixed
  have hl := bandScale_pos n m
  have hV := overlap_open n m
  have hg := gauge_on_overlap hi
  have G := context_on_overlap B hi
  have hclock := clock_band_transport h n m hi
  have hpot := temporalPotential_on hl hV overlap_map ha hd hg HS G hclock (hz.smooth m) $ hz.periodic m
  have hV' := slowDomain_open hV
  let o := Context.operators $ commonContext B
  refine reconstruct_on_overlap hi { temporalStage_primitive H ha hd commonGauge_length hfixed h (index h) axial with } ?_
  have hγ := (streamGamma_on hl _ k _ _ hg.frequency hV hpot).reweight $ by field_simp
  simp [addIncrement, add]
  refine { HS with mean := HS.mean.updated ⟨(streamBeta_on hl _ k _ _ (band_axial_transport ..) hV hpot).reweight $ by field_simp, temporalAtIndex_on hl hclock overlap_map (HS.thetaResidual G hV' hl.ne') (hth.smooth m) $ hth.periodic m, hγ⟩, aliasError := ?_ }
  intro z hz' θ i
  have := (((temporalAtIndex_on hl hclock overlap_map (HS.axialResidual G hV' hl.ne') (hz.smooth m) $ hz.periodic m).sub hγ).along hV'
    (W := fun _ ↦ o.fastCoefficient m • o.vT)
    (V := fun _ ↦ o.fastCoefficient n • o.vT)
    fun _ _ ↦ by
        simp [o, commonContext, CommonBaseContext.context, operators, graphOperators, coverPower_temporal, smul_smul]
        erw [hclock]
        rfl) z hz'
  simp_all only [State.errAlias, Pi.add_apply, HS.aliasError, mul_add, temporalAliasState, along, map_smul, smul_eq_mul, mul_assoc, single_apply, mul_ite, mul_zero, mul_neg]
  congr
theorem rank_on_overlap_of_primitive :
    StateBand n m k $ rankStageState commonGauge rankData ((0,1),0) (commonContext B) u :=
  have hg := rank_geometry_of_primitive H
  have hp := (rankStage_primitive H hg commonGauge_length axial).source (leftRadius_pos nominal)
  rankStageState_on (bandScale_pos n m) (ratioPower_pos (Q_pos n) (Q_pos m) _).ne'
    _ _ (overlap_open n m) overlap_map
    HS (context_on_overlap B hi) (rank_on_overlap n m) (gauge_on_overlap hi) hg H _ _ (band_axial_transport h n m k)
    (hp.smooth m) $ hp.periodic m
end
theorem sum_eq_mul_sum_of_support {ι : Type} [DecidableEq ι]
    s t (f g : ι → ℝ) a
    (hf : ∀ i, i ∉ s → f i = 0) (hg : ∀ i, i ∉ t → g i = 0)
    (he : ∀ i, f i = a * g i) :
    ∑ i ∈ s, f i = a * ∑ i ∈ t, g i := by
  rw [sum_subset subset_union_left fun i _ ↦ hf i, sum_subset subset_union_right fun i _ ↦ hg i, mul_sum]
  simp [he]
  rfl
open MovingField in
theorem seed_primitive :
    PrimitiveData standardRegion commonGauge.inner commonGauge.outer
      (commonContext B) $ seed B N0 :=
  have hp : CorrectionStep.OscillationPeriodic standardRegion.carrier (seed B N0).oscillation :=
    fun n R s _ θ Y k ↦ funext fun i ↦ sum_congr rfl fun l hl ↦ by
      have H := active_cover_le n (mem_product.1 hl).1
      have := piece_exactAmplitude_periodic standardRegion l.2 _ n H k (((R, s), Y), θ)
      have := chart_phase_periodic l.2 _ n H k (((R, s), Y), θ)
      simp_all [chartDeck, pointDeck, latticePoint, chartVelocity, vectorMode, mode, HarmonicCalculus.carrier]
  have hT := standardRegion.time_pos
  have hsm : AngularSmooth (slowDomain standardRegion.carrier) (seed B N0).oscillation :=
    fun n i ↦ ContDiffOn.sum fun l hl ↦ (contDiffOn_pi.mp (piece_smooth_of_radial _ _ (contDiffOn_realVector _ _ $ absoluteExactAmplitude_smooth _ _) (fun _ ↦ absoluteVelocity_zero_germ_outside _ _) $ piece_velocity_representation _ _ _ n) i).mono
      fun _ ↦ hT _
  have hs n i :
      SmOn (fun y ↦ Q n ^ A h *
        velocity certificate modulation upper B (BaseContextAssembly.physicalPoint h n y) i)
        $ positiveDomain standardRegion.carrier :=
    fun x hx ↦ (physicalComponent_smoothAt certificate modulation upper B n i $ hT _ hx.2).contDiffWithinAt
  have hsupport {n x} (hx : x.slowPair ∈ standardRegion.carrier)
      (hn : virtualStress certificate modulation upper B n x ≠ 0) :
      (profileMap (2 * h) x).radialCoord ∈ Icc (leftRadius nominal) (rightRadius nominal) := by
    have hR := lt_of_not_ge fun hh ↦ hn $ ite_eq_right $ not_lt_of_ge hh
    have ht := hT _ hx
    let e0 := normalizedCoordinates h x.1
    have hX : e0.2.1 ∈ Icc (activeLeft nominal) (activeRight nominal) := by
      by_contra hh
      apply hn
      have hj j : stressPair (coefficients certificate modulation) j e0.2 = 0 :=
        Prod.ext_iff.2 $
          if hl : e0.2.1 ≤ activeLeft nominal then aligned_stress_zero _ _ _ j $ .inl hl
          else modulated_stress_zero_right certificate modulation j (by grind) $ abs_le.mp (normalizedCoordinates_eta hpos hhalf ht).le
      rw [virtualStress_normalized certificate modulation upper B n ht hR]
      exact smul_eq_zero_of_right _ $ (slowSum_eq_leading_of_positive_zero _ _ _ fun j _ ↦ hj j).trans $ hj 0
    rw [show (profileMap (2 * h) x).radialCoord = _ from (profileRadius_ratio ..).symm.trans $ profileRadius_eq_sqrt ht hR]
    constructor
    all_goals
      apply sqrt_le_sqrt
      linarith [hX.1, hX.2]
  have hstress n : SmOn (virtualStress certificate modulation upper B n) (slowDomain standardRegion.carrier) := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    have hU := (slowDomain_open standardRegion.isOpen).mem_nhds hx
    by_cases hR : 0 < x.radialCoord
    · have ht := hT _ hx
      have hG := (normalizedCoordinates_smoothAt hpos hhalf ht).comp x contDiffAt_fst
      have hq := normalizedCoordinates_q_pos hpos hhalf ht
      exact ((contDiffAt_const.mul $ hG.fst.rpow_const_of_ne hq.ne').smul $ (slowSum_smoothAt (scales_strictMono ..) (stressPair_smooth $ coefficients_smooth ..) h $ mul_pos (Q_pos n) hq).comp x $ (scaleMap $ Q n).contDiff.contDiffAt.comp x hG).congr_of_eventuallyEq $ by
        filter_upwards [hU, (isOpen_lt continuous_const continuous_fst.fst).mem_nhds hR] with y hy hr
        exact virtualStress_normalized certificate modulation upper B n (hT _ hy) hr
    exact contDiffAt_const.congr_of_eventuallyEq $ by
      filter_upwards [hU, ((profileMap_smooth standardRegion).contDiffAt hU).fst.fst.continuousAt.eventually $ Iio_mem_nhds $ (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hR) $ sqrt_nonneg _).trans_lt $ leftRadius_pos nominal] with y hy hr
      by_contra hc
      exact hr.not_ge (hsupport hy hc).1
  ⟨⟨⟨rfl, fun _ hx ↦ (contDiffAt_const.mul $ contDiffAt_fst.fst.rpow_const_of_ne hx.1.ne').contDiffWithinAt⟩, by tauto⟩,
    ⟨⟨(hs · 0), fun n ↦ (hs n 1).congr fun x hx ↦ angularBase_physical certificate modulation upper B n (hT _ hx.2) hx.1,
      fun n ↦ (hs n 2).congr fun x hx ↦ axialBase_physical certificate modulation upper B n $ hT _ hx.2⟩,
      by tauto, by tauto, by tauto⟩,
    ⟨zero, zero, zero⟩,
    fun i j ↦ of_regular (bilinearCovariance_regular standardRegion hsm hsm (fun n _ i _ hx hn ↦ by
        have ht := hT _ hx
        have hq := qLength_pos standardRegion.coord_pos standardRegion.coord_lt_one ht
        by_contra hh
        refine hn $ sum_eq_zero fun l _ ↦ by
          beta_reduce
          rw [piece_velocity_representation, (absoluteVelocity_zero_germ_outside _ _ (mul_pos (Q_pos n) ht) $ by
            rw [amplitudeRadius_chart _ n ht, Set.mem_Icc, le_div_iff₀' hq, div_le_iff₀' hq]; exact hh).self_of_nhds, smul_zero]
          rfl) i j) $ hp.bilinearCovariance hp,
    ⟨fun n ↦ (hstress n).fst, fun n ↦ (movingSupport_iff _).1 fun x hx hn ↦ hsupport hx (hn ∘ congrArg fst), by tauto⟩, fun n ↦ (hstress n).snd, fun n ↦ (movingSupport_iff _).1 fun x hx hn ↦ hsupport hx (hn ∘ congrArg snd), by tauto⟩
theorem primary_primitive :
    PrimitiveData standardRegion commonGauge.inner commonGauge.outer
      (commonContext B) $ primary B N0 :=
  { seed_primitive B N0 with }
theorem temporal_primitive :
    PrimitiveData standardRegion commonGauge.inner commonGauge.outer
      (commonContext B) $ temporal B N0 :=
  temporalStage_primitive (primary_primitive B N0) (leftRadius_pos nominal)
    (radialExponent_pos outgoing.h_nonneg) commonGauge_length rfl ..
theorem initialized_primitive :
    PrimitiveData standardRegion commonGauge.inner commonGauge.outer
      (commonContext B) $ initialized B N0 :=
  { ranked_primitive_of_seed B N0 $ seed_primitive B N0 with }
theorem primary_on_overlap B N0 n m k (hi : index h n + k = index h m) :
    StateBand n m k $ primary B N0 := by
  classical
  refine reconstruct_on_overlap hi (seed_primitive B N0) { errorState_band .. with
    oscillation := ?_, oscillatoryPressure := ?_, gaussian := ?_ }
  all_goals
    intro x hx θ
    intros
    apply sum_eq_mul_sum_of_support
  all_goals
    intro l
    try (simp +contextual [piece_velocity_inactive, piece_pressure_inactive, piece_excluded_inactive, hx.1]; done)
  exact (congrFun · _) ∘ piece_velocity_inactive l m (overlap_map hx) θ
  exact congrFun (piece_velocity_band standardRegion _ _ n m k hi _) _
  exact piece_pressure_inactive l m (overlap_map hx) θ
  exact piece_pressure_band _ _ n m k hi _
  exact (congrFun · _) ∘ piece_excluded_inactive l m (overlap_map hx) θ
  exact congrFun (piece_excluded_band _ _ n m k hi _) _
theorem initialized_on_overlap B N0 n m k (hi : index h n + k = index h m) :
    StateBand n m k $ initialized B N0 :=
  have hR := rank_on_overlap_of_primitive hi (temporal_primitive B N0) $ temporal_on_overlap_of_primitive hi (primary_primitive B N0) (primary_on_overlap B N0 n m k hi) rfl
  { hR with aliasError := fun x hx θ i ↦ (congrArg₂ (· + ·) (hR.aliasError x hx θ i) $ pressureAlias_on_overlap hi (ranked_primitive_of_seed B N0 $ seed_primitive B N0) hR x hx θ i).trans (mul_add ..).symm }
end ActualInitialCoherence

-- === NavierStokes.ActualInitialMeanEquation ===
namespace ActualInitialMeanEquation
open CorrectionStep CorrectionInitialization.ActualPrimary ActualInitialCoherence ChartScales Complex CorrectionInitialization.CommonWindow CylindricalResidual FinalSlowBase Finset LiftedMeanResidual LinearWaveResidual Real PhysicalResidualBridge.ScaledGraph PrimaryTargetBounds TorusInverse LocalSignedRequest MeanStageRegularity PressureStream Operators MovingField SlowBorelBase ActualBaseResidual
abbrev strip := standardStrip
section
variable {x : MeanPoint} (hx : x ∈ strip.domain)
include hx
theorem strip_radius : 0 < x.1.1 :=
  nativeStrip_radius hx
theorem strip_time : 0 < x.slowPair.1 :=
  nativeStrip_time hx
end
/-- The angular average of a finite harmonic sum is the sum of its zero modes. -/
theorem angularSum_data {ι} {V} L
    {f : WavePoint → ℝ} (a : ι → HarmonicFields.Coefficients MeanPoint) (k : ι → ℝ)
    (Φ : ι → MeanPoint → ℝ) (kp : ι → ℤ) (hn : ∀ l, kp l ≠ 0)
    (hf : ∀ y, f y = ∑ l ∈ L, (field (a l) (k l) (Φ l) (kp l) y).re) :
    PeriodicOn V f ∧ ∀ x, realAngularMean (fun θ ↦ f (x, θ)) =
      ∑ l ∈ L, (a l 0 x).re :=
  funext hf ▸ ⟨fun _ _ _ ↦ sum_congr rfl fun _ _ ↦ congrArg re $ field_angular_periodic ..,
    fun x ↦ (realAngularMean_sum fun _ _ ↦ continuous_re.comp $ field_angular_continuous ..).trans $
      sum_congr rfl fun l _ ↦ realAngularMean_field _ _ _ (hn l) x⟩
variable {coord} {c : Context MeanPoint} {U : SlowRegion coord} {g : GaugeData Plane} {x : MeanPoint}

theorem streamIncrement_meanDivergence
    {axial slowTime temporal}
    (hcompat : c.operators = graphOperators g.radial c.epsilon c.operators.fastCoefficient
      axial slowTime temporal)
    {a f} (hf : GaugeMomentBalances.MovingField U g.inner g.outer f) n
    (hx : x.slowPair ∈ U.carrier) (hr : x.1.1 ≠ 0) :
    meanDivergence c (streamIncrement g axial c a f) n x = 0 := by
  rw [meanDivergence, hcompat, graphOperators_dr]
  simp [graphOperators, dz, ← smul_eq_mul, ← map_smul]
  exact stream_divergence_zero _ _
    (((hf.smooth n).contDiffAt_open (slowDomain_open U.isOpen) hx).of_le (nat_le_infty 2))
    (physicalSpeed_smooth _ _ hr) hr
theorem coordinate_divergence_eq {a : SpaceTime → Space}
    {t q} (ha : DfAt a (t,q)) :
    cylindricalDivergence coordinateRadius
      (spaceDirection 0) (spaceDirection 1)
      (spaceDirection 2) (fun z i ↦ a z i) (t,q) =
    vectorDivergence (fun y ↦ a (t,y)) q := by
  simp [cylindricalDivergence, along_space_slice_component ha, coordinateRadius, vectorDivergence,
    div_eq_mul_inv, mul_comm]
theorem base_divergence B n {x} (hx : x ∈ liftDomain strip.domain) :
    cylindricalDivergence (liftScalar (commonContext B).radius)
      (radialDirection (commonContext B) n) LiftedMeanResidual.angularDirection
      (axialDirection (commonContext B) n)
      (baseLift (commonContext B) n) x = 0 := by
  have hx' : x ∈ positiveRadialChart := ⟨strip_radius hx, strip_time hx⟩
  refine (divergence_germ radius _ angularDirection _
    (eventually_of_mem (positiveRadialChart_open.mem_nhds hx') fun _ hy ↦
      velocityAtScale_eq_baseComponents certificate modulation upper B _ n hy)).self_of_nhds.symm.trans ?_
  let a : SpaceTime → Space :=
    velocityComponents $ velocity certificate modulation upper B
  have ha : SmOn a past :=
    velocityComponents_smooth $ velocity_smooth certificate modulation upper B
  have hac i : ContDiffOn ℝ ∞ (a · i) past := by
    fun_prop
  have hs := (cylinderPullback (Q_pos n) h (index h n)).divergence
    (sqrt_pos_of_pos $ Q_pos n).ne' hac hx' hx'.1.ne'
  have ht : (bandCylinder h _ x).1 < 1 :=
    physicalPoint_time (Q_pos n) hx'.2
  rw [(coordinate_divergence_eq $ (ha.contDiffAt_open past_isOpen ⟨ht, trivial⟩).diffAt).trans $ (cartesianDivergence_components
      (((velocity_smooth certificate modulation upper B).contDiffAt
    $ past_isOpen.mem_nhds (show (_, chart (bandCylinder h (Q n) x).2) ∈ past from ⟨ht, trivial⟩)).diffAt.comp _ $ differentiableAt_const _ |>.prodMk differentiableAt_id) $ ne_of_gt $ by
          simpa [bandCylinder] using
            mul_pos (sqrt_pos_of_pos $ Q_pos n) hx'.1).symm.trans
      $ (baseVelocity_divergence_zero (scales_strictMono ..) hpos hhalf
          (coefficients_smooth certificate modulation) _ ht _), mul_zero] at hs
  simp [a, velocityComponents, components] at hs ⊢
  assumption
theorem strip_to_positive {x} (hx : x ∈ strip.domain) :
    x ∈ positiveDomain standardRegion.carrier :=
  ⟨strip_radius hx, hx.1⟩
variable (B : ℕ)
theorem common_graphOperators :
    (commonContext B).operators = graphOperators commonGauge.radial
      (commonContext B).epsilon (commonContext B).operators.fastCoefficient
      ((0,1),0) ((1,0),0) (vector .temporal) := rfl
theorem initialized_meanSolenoidal N0 n {x : MeanPoint} (hx : x ∈ strip.domain) :
    meanDivergence (commonContext B) (initialized B N0).mean n x = 0 := by
  have ha := leftRadius_pos nominal
  have hd := radialExponent_pos outgoing.h_nonneg
  have hs := hx.1
  have hr := (strip_radius hx).ne'
  have hU := slowDomain_open standardRegion.isOpen
  have hp := primary_primitive B N0
  have ht := temporal_primitive B N0
  have hg := rank_geometry_of_primitive ht
  erw [meanDivergence_updated _ hU ht.mean.regular.smooth (rankIncrement_moving hg commonGauge_length _).regular.smooth n hs,
    streamIncrement_meanDivergence (common_graphOperators B) (rankPotential_moving hg commonGauge_length) n hs hr, add_zero,
    meanDivergence_updated _ hU hp.mean.regular.smooth (temporalIncrement_moving hp ha hd commonGauge_length rfl ..).regular.smooth n hs, streamIncrement_meanDivergence (common_graphOperators B)
      (temporalPotential_moving hp ha hd commonGauge_length rfl h _) n hs hr, add_zero]
  change meanDivergence _ ⟨0, 0, 0⟩ n x = 0
  simp [meanDivergence, dr, dz, graphDerivative]
end ActualInitialMeanEquation

-- === NavierStokes.CycleMeanEquation ===
namespace CycleMeanEquation
open AddMonoidAlgebra Complex Finset LiftedMeanResidual
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
open HarmonicStructurePreservation
section
variable {s : StripData D} {ι : Type}
theorem fieldSum_smooth labels {b : ι → HarmonicBlock D}
    (hphase : ∀ l n, SmOn ((b l).phase n) s.domain)
    (hvel : ∀ l n i, SmoothCoefficients s.domain $ (b l).velocity n i) :
    AngularSmooth s.domain (LabelSumBounds.fieldSum labels fun l ↦ (b l).oscillation) :=
  fun n i ↦ ContDiffOn.sum fun l _ ↦
    reCLM.contDiff.comp_contDiffOn $ field_smoothOn (hvel l n i) (hphase l n) _ _

/-- Finite sums of the solenoidal modes give the divergence of the assembled field. -/
theorem fieldSum_divergence_zero {s c} {ι : Type}
    labels {b : ι → HarmonicBlock D}
    (hphase : ∀ l n, SmOn ((b l).phase n) s.domain)
    (hvel : ∀ l n i, SmoothCoefficients s.domain $ (b l).velocity n i)
    (hz : ∀ l, ZeroMode $ b l) (hs : ∀ l, ModeSolenoidal s c $ b l)
    n {x} (hx : x ∈ liftDomain s.domain) :
    cylindricalDivergence (liftScalar c.radius)
      (radialDirection c n) LiftedMeanResidual.angularDirection
      (axialDirection c n)
      (LabelSumBounds.fieldSum labels (fun l ↦ (b l).oscillation) n) x = 0 := by
  let J l := univ.biUnion fun i ↦ (blockAmplitude (b l) n i).support
  have hsum l y i : (b l).oscillation n y i = ∑ j ∈ J l, (singleMode (b l) j n y i).re := by
    unfold singleMode vectorField field amplitude
    simp only [evaluate_single, ← re_sum,
      ← evaluate_over _ (J l) fun j hj ↦ mem_biUnion.mpr ⟨i, mem_univ _, hj⟩]
    exact (congrArg re $ field_realCoefficients ..).symm
  unfold LabelSumBounds.fieldSum
  simp_all [sum_sigma']
  apply divergence_sum_map_zero reCLM
  exact fun j _ i ↦ ((singleMode_contDiffOn (hvel _) (hphase _) _ n i).contDiffAt_open (liftDomain_open s.isOpen_domain) hx).diffAt
  · intro p _
    by_cases hj : p.2 = 0
    · unfold singleMode vectorField cylindricalDivergence along
      simp_all [amplitude_zero $ hz _, ← Pi.zero_def]
    exact hs _ _ hj n x hx
end
end CycleMeanEquation

-- === NavierStokes.CorrectionAnalyticStep ===
namespace CorrectionAnalyticStep
theorem symmetric_add {a b : HarmonicFields.Coefficients α} (ha : ConjugateSymmetric a) (hb : ConjugateSymmetric b) :
    ConjugateSymmetric $ a + b := by simp_all [ConjugateSymmetric]
end CorrectionAnalyticStep

end NavierStokes
end

noncomputable section
namespace NavierStokes
open Filter Function Set WeightedClasses CorrectionInitialization ErrorHarmonics HarmonicResidual VariableGaugeMean CorrectionState BaseContextAssembly MeanIncrementBounds PeriodizedWaveBounds LinearWaveBounds CommonWindow ActualPrimaryCoherence PrimaryCopyBounds CurlClassBounds ActualGaussianCoverage
-- === NavierStokes.GaugeRadialResidualBounds ===
namespace GaugeRadialResidualBounds
open PressureStream LocalSignedRequest
def radialMinusAlias g
    c (u : State MeanPoint) := fun n x ↦
  u.radialResidual c n x - pressureAliasState g c u n (x, 0) 0
theorem pressureDefect_eq_mass (c : Context MeanPoint) (u : State MeanPoint) n s :
    pressureDefect c u n s = pressureMass (u.gr c n) s := by
  unfold pressureDefect radialMoment
  simp
section
variable {coord cL cR : ℝ} (U : SlowRegion coord) (g : GaugeData Plane) (ha : 0 < g.inner) (hd : 0 < g.exponent) (hcL : 0 < cL) (hcR : 0 < cR) (epsilon slow : Nseq) (scaleBounds : JetScaleBounds epsilon slow) (hell : ∀ n, g.length n = qLength coord)
include hell hd in
theorem radialMinusAlias_class (c : Context MeanPoint) u
    (H : MeanStateRegularity.PrimitiveData U g.inner g.outer c u)
    (hr : ∀ n x, c.operators.dr u.pressure n x = graphDr
      (physicalSpeed g.exponent $ g.frequency n)
      ((0 : Plane), g.radialDirection) (u.pressure n) x)
    (hfixed : (reconstructState g c u).pressure = u.pressure)
    {alpha} :
    let s := movingStripData U g.outer ha hcL hcR scaleBounds
    UnweightedClass (PhysicalMeanDomain.localSlowStripData U.isOpen scaleBounds) alpha (pressureDefect c u) →
    MeanClass s alpha (radialMinusAlias g c u) := by
  intro s hdebt
  apply class_congr $ zero_add alpha ▸ Class.mul_coefficient (density_meanClass_moving ..).neg $ PhysicalMeanDomain.lift_slow_jets s _ (fun _ ↦ And.left) hdebt
  intro n x hx
  have H := (pressureSource_shell U ha g.inner_lt_outer $ H.source ha).1
  have := (compactPrimitive_radial_identity ha g.inner_lt_outer hd (g.frequency n) g.radialDirection (H.smooth n) (H.supported n) hx.1).2
  simp [radialMinusAlias, State.radialResidual, hr, ← congrFun hfixed n, reconstructState, meanPressure, hell, pressureAliasState, pressureDefect_eq_mass, VariableGaugeMean.pressureSource] at this ⊢
  linarith
end
end GaugeRadialResidualBounds

-- === NavierStokes.ActualPrimaryDynamics ===
section
open ContinuousLinearMap CorrectionInitialization.ActualPrimary ChartScales SignedWaveUpdate WaveEdgeExtension Real
variable {B N0 : ℕ} {E : Type*}
namespace ActualPrimaryDynamics
open HarmonicCalculus HarmonicWaveInteraction LinearWaveResidual ParticularWaveBounds PhysicalParticularWave PrimaryPulseBounds TangentProjection CoordinateAlgebra ActualSignedGeometry GaussianTailFlat ClosedNativeWaveIdentities Complex LocalSignedRequest MovingFrameODE PhaseCalculus PrimaryTargetBounds BaseChartJets PeriodicPhaseAssembly PrimaryODE FrameCopy ActualPhaseDefect PhaseEstimates PhaseJetBounds
export ActualPrimaryCoherence.CopyChart (copyLinear copyPoint copyPoint_affine
  copyPoint_hasFDerivAt copyPoint_smooth radialScale radialScale_pos
  clockScale copyLinear_fast
  copyPoint_radius waveCopyLinear_radial copyPoint_time_pos native_base_differentiable normalScale
  normalScale_pos normal_eq_copy_germ)
variable (L : Label B N0) (n) in
def coefficientPoint : LinR WavePoint MeanPoint :=
  ((nativeSlow L).prod (snd ℝ SlowPoint R2)).comp
    ((toAbsolute n).toContinuousLinearMap.comp (fst ℝ MeanPoint ℝ))
section
variable (j) (L : Label B N0) (n) (z)
abbrev referenceAction :=
  baseOperator ((phases B N0 j).phase.F L z.1) ((phases B N0 j).phase.shear L (clockReadout z))

abbrev referenceRhs (v : Space) :=
  let P := phases B N0 j
  projectedRhs (P.phase.normal L (clockReadout z)) (P.phase.velocity L (clockReadout z))
    v (referenceAction j L z v) 0 ((P.frame L).viscosity (clockReadout z))
def nativeUnit (x : MeanPoint) :=
  normalizedPulse ((phases B N0 j).frame L)
    ((phases B N0 j).lam L) ((phases B N0 j).u L) ((phases B N0 j).L L)
    $ pulseCoordinates L x
theorem nativeUnit_eq x :
    nativeUnit j L x = ((phases B N0 j).frame L).ambientSolve 0 1
      (primarySeed 0 (referenceP ((phases B N0 j).lam L) ((phases B N0 j).u L)
        ((phases B N0 j).L L) ·.2)) 0 (clockReadout x) := by
  simp [nativeUnit, normalizedPulse, clockDiv_apply, length_sign, mul_div_cancel₀ _ ((phases B N0 0).L_pos L).ne']
  rfl

variable {z}
theorem nativeUnit_hasDerivAt
    (hp : z.1 ∈ (preparedDomain B N0).carrier L)
    (ht : z.2.2 / (phases B N0 0).L L ∈ Ioo 0 1) :
    HasDerivAt (fun t ↦ nativeUnit j L (z.1, (z.2.1, t)))
      (referenceRhs j L z (nativeUnit j L z)) z.2.2 := by
  replace ht : z.2.2 ∈ Ioo 0 ((phases B N0 0).L L) := by simpa [div_lt_one, (phases ..).L_pos] using ht
  let P := phases B N0 j
  have hz : clockReadout z ∈
      ((preparedDomain B N0).slot P.openV).carrier L :=
    ⟨hp, P.interval L $ Ioo_subset_Icc_self ht⟩
  simp only [nativeUnit_eq, referenceRhs]
  rw [← P.frame_normal L hz, ← show (P.frame L).normalMotion (clockReadout z) = P.phase.velocity L (clockReadout z) from FrameData.ofNormalLocal_normalMotion (P.frame_tail_ne L hz)]
  simpa using!
    ((P.frame L).ambientSolve_hasDerivWithinAt (P.L_pos L) 1
      _ 0
      ((sourcePair hp).coefficient_continuous j)
      (by simp [Pi.zero_def, continuousOn_const])
      hp ((sourcePair hp).kinematics j) $ Ioo_subset_Icc_self ht).hasDerivAt $ Icc_mem_nhds ht.1 ht.2
def velocityScale :=
  Q n ^ A h /
    Q (cellBand L) ^ A h
theorem along_copy [NormedAddCommGroup E] [NormedSpace ℝ E] (L : Label B N0) n k (f : MeanPoint → E) {x v} (hd : HasDerivAt (fun t ↦ f ((copyPoint j L n k x).1,
      ((copyPoint j L n k x).2.1,t))) v (copyPoint j L n k x).2.2) (hf : DfAt (f $ copyPoint j L n k ·) x) :
    along ((commonDirections B).fastField n)
      (f $ copyPoint j L n k ·) x = clockScale L n • v := by
  refine lineDeriv_eq hf (hd.scomp_of_eq 0 ((hasDerivAt_mul_const _).const_add (copyPoint j L n k x).2.2) ?_) fun t ↦ congrArg f ?_
  all_goals simp [copyPoint_affine j L n k (x + _), copyPoint_affine j L n k x, copyLinear_fast, Prod.ext_iff, add_right_comm]
section
variable (k x)
def copyAmplitude x :=
  velocityScale L n • complexify (attachedRawVelocity j L $ copyPoint j L n k x)
def copyPressure x :=
  pressureWeight h (Q n) (Q $ cellBand L) • attachedRawPressure j L (copyPoint j L n k x)
def copyVelocity :=
  velocityScale L n • attachedRawVelocity j L (copyPoint j L n k x)
def copyMotion :=
  (normalScale L n * clockScale L n) •
    (phases B N0 j).phase.velocity L $ clockReadout $ copyPoint j L n k x
def unitAction :=
  clockScale L n • referenceAction j L (copyPoint j L n k x)
def copyAction := unitAction j L n k x (copyVelocity j L n k x)
end
def unitPulse k x :=
  nativeUnit j L $ copyPoint j L n k x
variable {j L n} in
private theorem coefficientGerms [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a} {f : MeanPoint → E} (hf : ∀ {y}, f y ≠ 0 → y.2 ∈ (clockWindow L).core) {x : WavePoint} :
    let F y := Q n ^ a • (Q (cellBand L) ^ (-a) •
      copySum (fun i ↦ f ∘ nativeCopyArgument j L i) (coefficientPoint L n y))
    (∀ k, (copyPoint j L n k x).2 ∈ (clockWindow L).core →
      GermEq x F (fun y ↦ ratioPower (Q n) (Q (cellBand L)) a • f (copyPoint j L n k y))) ∧
    ((∀ k, (copyPoint j L n k x).2 ∉ (clockWindow L).core) → GermEq x F 0) := by
  have hs := nativeCopy_support (j := j) fun _ ↦ hf
  refine ⟨fun k hk ↦ ?_, fun hk ↦ ?_⟩
  · filter_upwards [(coefficientPoint L n).continuous.continuousAt.eventually (copySum_germ hs hk)] with y hy
    change _ = f (copyPoint j L n k y) at hy
    simp [hy, ratioPower, rpow_neg (Q_pos _).le, div_eq_mul_inv, smul_smul]
  · filter_upwards [(coefficientPoint L n).continuous.continuousAt.eventually (copySum_zero_germ hs hk)] with y hy
    simp_all [comp_def]
section
variable (k) {x}
theorem coefficient_zero_germs {x}
    (hc : ∀ k, (copyPoint j L n k x).2 ∉ (clockWindow L).core) :
    ((chartCoefficients j L).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      ((chartCoefficients j L).pressure n =ᶠ[𝓝 x] fun _ ↦ 0) :=
  ⟨(coefficientGerms attachedComplexVelocity_core).2 hc,
    (coefficientGerms attachedRawPressure_core).2 hc⟩
theorem velocityScale_pos : 0 < velocityScale L n :=
  div_pos (rpow_pos_of_pos (Q_pos n) _) $ rpow_pos_of_pos (Q_pos _) _
theorem slow_radial_derivative a {f}
    (hf : DfAt f (copyPoint j L n k x).1) :
    along ((commonDirections B).radialField n)
      (fun y ↦ a * f (copyPoint j L n k y).1) x =
      a * radialScale L n * slowR f (copyPoint j L n k x).1 := by
  have hr : (copyLinear j L n ((commonDirections B).radialField n x)).1 = radialScale L n • eR.1.1 :=
    (waveCopyLinear_radial j L n x).1
  erw [along, rDeriv, ((hf.hasFDerivAt.comp x (copyPoint_hasFDerivAt j L n k x).fst).const_mul a).fderiv]
  simp [hr, eR, slowR, -Prod.smul_mk]
  ring
theorem copy_shear_function (v : MeanPoint → Space)
    (hR : 0 < x.1.1.1) (hT : 0 < x.1.slowPair.1) :
    shear ((chartCoefficients j L).radius n)
      ((chartCoefficients j L).frequencyBase n) ((chartCoefficients j L).axialBase n)
      ((commonDirections B).radialField n)
      (fun y ↦ velocityScale L n • complexify (v $ copyPoint j L n k y)) x =
    (clockScale L n * velocityScale L n) • complexify
      (baseOperator ((phases B N0 j).phase.F L (copyPoint j L n k x).1)
        ((phases B N0 j).phase.shear L $ clockReadout $ copyPoint j L n k x)
        $ v $ copyPoint j L n k x) := by
  obtain ⟨hF,hG⟩ := native_base_differentiable j L n k hR hT
  have := continuousAt_const.eventually_lt continuousAt_fst.fst.snd.fst hT
  have hf : (chartCoefficients j L).frequencyBase n =ᶠ[𝓝 x] fun y ↦ clockScale L n * (phases B N0 j).phase.F L (copyPoint j L n k y).1 := by
    filter_upwards [continuousAt_const.eventually_lt continuousAt_fst.fst.fst hR, this] with y hyR hyT
    simpa [copyPoint, chartCopyPoint, nativeSlow_toAbsolute_eq_slowChange, chartCoefficients, frequencyBase, phase_frequency] using frequencySlow_change certificate modulation upper B n _ hyT hyR
  have : (chartCoefficients j L).axialBase n =ᶠ[𝓝 x] fun y ↦ velocityScale L n * (phases B N0 j).phase.G L (copyPoint j L n k y).1 := by
    filter_upwards [this] with y hyT
    simp only [copyPoint, chartCopyPoint, nativeSlow_toAbsolute_eq_slowChange]
    exact axialSlow_change certificate modulation upper B n _ hyT
  unfold shear
  rw [(along_germ hf _).eq_of_nhds, slow_radial_derivative j L n k _ hF, (along_germ this _).eq_of_nhds, slow_radial_derivative j L n k _ hG, hf.eq_of_nhds]
  ext i
  fin_cases i
  all_goals simp [chartCoefficients, baseAction, PhaseFamily.shear, shearVector, tail, unitTheta, copyPoint_radius, clockScale, velocityScale, velocityWeight, ratioPower, clock_eq_velocity_radial (Q_pos n) (Q_pos (cellBand L)) h]
  all_goals ring
variable (hc : (copyPoint j L n k x).2 ∈ (clockWindow L).core)
include hc
theorem amplitude_germ :
    (chartCoefficients j L).amplitude n =ᶠ[𝓝 x] copyAmplitude j L n k :=
  (coefficientGerms attachedComplexVelocity_core).1 k hc

theorem pressure_germ :
    (chartCoefficients j L).pressure n =ᶠ[𝓝 x] copyPressure j L n k :=
  (coefficientGerms attachedRawPressure_core).1 k hc
end
theorem damping_scale (L : Label B N0) n (N : Space) :
    epsilon h n * (carrier h n : ℝ)^2 * ‖normalScale L n • N‖^2 =
      clockScale L n * (epsilon h (cellBand L) *
        (carrier h $ cellBand L : ℝ)^2 * ‖N‖^2) := by
  have : 0 < (carrier h n : ℝ) := chartCoefficients_frequency_pos 0 L n
  have := Q_pos $ cellBand L
  simp [normalScale, radialScale, clockScale, clockWeight, ratioPower, epsilon, norm_smul,
    mul_pow, div_pow, rpow_add, Q_pos]
  field_simp
  rw [← rpow_mul_natCast (Q_pos n).le, ← rpow_mul_natCast this.le]
  norm_num; ring
variable (U : SlowRegion (2*h)) (k) {x : WavePoint} (hR : 0 < x.1.1.1) (hT : 0 < x.1.slowPair.1)
include hR hT
theorem copy_ode
    (hc : (copyPoint j L n k x).2 ∈ (clockWindow L).core)
    {v : MeanPoint → Space} (c : ℝ)
    (hf : DfAt (v $ copyPoint j L n k ·) x)
    (hd : let z := copyPoint j L n k x
      HasDerivAt (fun t ↦ v (z.1, (z.2.1, t))) (referenceRhs j L z (v z)) z.2.2) :
    let u y := c • v (copyPoint j L n k y)
    let N := (chartCoefficients j L).normal (productStrip $ nativeStrip nominal U)
      (commonDirections B) n x
    along ((commonDirections B).fastField n) u x =
      projectedRhs N (copyMotion j L n k x) (u x) (unitAction j L n k x (u x)) 0
        (epsilon h n * (carrier h n : ℝ)^2 * ‖N‖^2) := by
  dsimp only
  rw [along_copy j L n k (c • v ·) (hd.const_smul c) $ hf.fun_const_smul c,
    (normal_eq_copy_germ j L n U k hR hT hc).self_of_nhds, damping_scale]
  simpa only [copyMotion, unitAction, _root_.smul_apply, Pi.smul_apply, map_smul, smul_smul, mul_comm c $ clockScale L n, smul_zero] using! (projectedRhs_rescale
      _ _ (v _) _ 0 _ c _ $ ne_of_gt $ normalScale_pos L n).symm

theorem unitPulse_ode
    (hp : (copyPoint j L n k x).1 ∈
      (preparedDomain B N0).carrier L)
    (ht : (copyPoint j L n k x).2.2 / (phases B N0 j).L L ∈ Ioo 0 1)
    (hc : (copyPoint j L n k x).2 ∈ (clockWindow L).core) :
    along ((commonDirections B).fastField n)
      (unitPulse j L n k) x =
      projectedRhs
        ((chartCoefficients j L).normal
          (productStrip $ nativeStrip nominal U)
          (commonDirections B) n x)
        (copyMotion j L n k x) (unitPulse j L n k x)
        (unitAction j L n k x $ unitPulse j L n k x) 0
        (epsilon h n * (carrier h n : ℝ)^2 *
          ‖(chartCoefficients j L).normal
            (productStrip $ nativeStrip nominal U)
            (commonDirections B) n x‖^2) := by
  simpa using! copy_ode j L n U k hR hT hc 1
    ((((phases ..).pulse_jets.smooth L).contDiffAt $ (((preparedDomain B N0).isOpen L).prod isOpen_Ioo).mem_nhds ⟨hp, ht⟩).comp _
      ((pulseCoordinates L).contDiff.comp $ copyPoint_smooth ..).contDiffAt).diffAt
    $ nativeUnit_hasDerivAt j L hp ht
theorem unitPulse_action :
    complexify (unitAction j L n k x $ unitPulse j L n k x) =
      shear ((chartCoefficients j L).radius n)
        ((chartCoefficients j L).frequencyBase n) ((chartCoefficients j L).axialBase n)
        ((commonDirections B).radialField n)
        (complexify $ unitPulse j L n k ·) x := by
  apply smul_right_injective _ (velocityScale_pos L n).ne'
  simpa [unitAction, unitPulse, smul_smul, mul_comm, shear_smul] using (copy_shear_function j L n k _ hR hT).symm
end
variable (U) (j) (L : Label B N0) (n) {x} (hx : x ∈ positiveRadialChart)
include hx
/-- Primary, signed, and particular copies have the same local background jets. -/
theorem chart_rawJets {f p ψ} (freq : ℕ → ℝ)
    (hf : SmAt (f n) x) (hp : DfAt (p n) x) (hψ : SmAt (ψ n) x) :
    RawJetsAt { chartCoefficients j L with amplitude := f, pressure := p, frequency := freq }
      (primaryChartStrip U) (commonDirections B) ψ n x :=
  have hs : SmAt (·.1.1) x := contDiffAt_fst.comp x contDiffAt_fst
  have ⟨hr, hF, hG⟩ :
      SmAt ((chartCoefficients j L).radialBase n) x ∧
      SmAt ((chartCoefficients j L).frequencyBase n) x ∧
      SmAt ((chartCoefficients j L).axialBase n) x :=
    ⟨((radialSlow_smoothAt certificate modulation upper B n hx.2).comp x hs :),
      ((frequencySlow_smoothAt B n hx.1 hx.2).comp x hs :),
      ((axialSlow_smoothAt B n hx.2).comp x hs :)⟩
  ⟨piece_geometry U B n x hx,
    (chart_phase_smooth j L n).contDiffAt_open positiveRadialChart_open hx,
    hr.diffAt, hF.diffAt, hG.diffAt, hf, hp, hψ, piece_normal_ne U j L n hx⟩
theorem linearResidual_eq i :
    chartLinearResidual U j L n x i =
      chartGoodField U j L n x i + chartExcluded j L n x i := by
  have ht :=
    mem_of_superset (positiveRadialChart_open.mem_nhds hx) fun _ ↦ And.right
  unfold chartLinearResidual chartGoodField chartExcluded chartExact chartGood vectorMode mode
  simpa [add_mul] using
    congrArg (re ∘ (· i)) $ (chart_rawJets U j L n hx (chartCoefficients j L).frequency
      ((chart_amplitude_smooth j L n).contDiffAt ht)
      ((chart_pressure_smooth j L n).contDiffAt ht).diffAt
      (chart_cutoff_smooth ..).contDiffAt).cancellation (chartCoefficients_angular ..) 0 $ by
      simp only [Pi.zero_apply, add_zero, smul_eq_zero, or_iff_not_imp_left]
      intro hg
      have ⟨hR, hT⟩ := hx
      rcases exists_or_forall_not (fun k ↦ (copyPoint j L n k x).2 ∈ (clockWindow L).core) with ⟨k,hk⟩ | hc
      apply (principal_germ (amplitude_germ j L n k hk) (pressure_germ j L n k hk) ..).eq_of_nhds.trans
      have hD := ((attachedRawVelocity_smooth B N0 j L).contDiffAt
        $ nativeSlowDomain_open.mem_nhds $ copyPoint_time_pos j L n k hT).diffAt.comp x (copyPoint_hasFDerivAt j L n k x).differentiableAt
      have hwin : |(copyPoint j L n k x).2.2 / (phases B N0 0).L L - 1/2| < 1/3 := lt_of_not_ge fun hn ↦ hg $ by
        convert profile_zero hn using 1
        simp [chartCutoff, periodicGaussian, (periodicClock_germ _ _ (clockWindow_injective j L) k hk).self_of_nhds]
        rfl
      have hp : copyPressure j L n k x = projectedPressure (carrier h n)
            ((chartCoefficients j L).normal (productStrip $ nativeStrip nominal U)
              (commonDirections B) n)
            (copyMotion j L n k) (copyVelocity j L n k) (copyAction j L n k) 0 x := by
        let z := copyPoint j L n k x
        let N := (phases B N0 j).phase.normal L $ clockReadout z
        let Ndot := (phases B N0 j).phase.velocity L $ clockReadout z
        let u := attachedRawVelocity j L z
        let K : ℝ := carrier h n
        let Kr : ℝ := carrier h $ cellBand L
        have hKr : Kr ≠ 0 := (chartCoefficients_frequency_pos j L _).ne'
        have hscale : clockScale L n * velocityScale L n / normalScale L n * (Kr / K) =
            pressureWeight h (Q n) (Q $ cellBand L) :=
          pressure_scaling (Q_pos n) (Q_pos _) (chartCoefficients_frequency_pos j L n).ne' hKr h
        unfold copyPressure projectedPressure
        rw [show attachedRawPressure j L z =
            I * (pressureCoefficient N Ndot u (referenceAction j L z u) 0 : ℂ) / Kr by
          by_cases hr : nativeRadius h z ∈ Ioo (leftRadius nominal) (rightRadius nominal) <;>
            simp [z, u, attachedRawPressure, attachedRawVelocity,
              nativeExtension_inside, nativeExtension_outside, hr, outerRawPressure, outerRawVelocity, clockDiv_apply, outerCutoff_one hwin.le, -baseOperator_apply]
          rfl
          simp [pressureCoefficient], (normal_eq_copy_germ j L n U k hR hT hk).self_of_nhds, ← hscale]
        simpa [copyMotion, copyVelocity, copyAction, unitAction, smul_smul, mul_comm, N, Ndot, K] using
          (pressure_value_rescale (K := K) (r := clockScale L n)
            hKr (normalScale_pos L n).ne' N Ndot u _ 0).symm
      dsimp [WaveCoefficients.normal] at hp
      ext i
      simpa [LinearWaveResidual.principal, ← hp, copyVelocity] using! congrFun (principal_eq_neg_source_of_projected
        _ (carrier h n) (chartCoefficients_frequency_pos j L n).ne'
        _ _ _ _ _ _ _ _
        (copyVelocity j L n k) _ (copyAction j L n k) 0
        (hD.fun_const_smul _)
        (copy_ode j L n U k hR hT hk _ hD $ by
          intro z
          by_cases hr : nativeRadius h z ∈
              Ioo (leftRadius nominal) (rightRadius nominal)
          · have he : (fun t ↦ attachedRawVelocity j L (z.1,(z.2.1,t))) =ᶠ[𝓝 z.2.2]
                fun t ↦ rawVelocity j L (z.1,(z.2.1,t)) := by
              filter_upwards [(show Continuous (|· / (phases B N0 0).L L - 1/2|) by fun_prop).continuousAt.eventually_lt continuousAt_const hwin] with t ht
              rw [attachedRawVelocity, nativeExtension_inside (x := (z.1, (z.2.1, t))) _ hr]
              simp [outerRawVelocity, clockDiv_apply, outerCutoff_one ht.le]
            rw [he.eq_of_nhds]
            refine .congr_of_eventuallyEq ?_ he
            by_cases hm : spatialMask L z.1 = 0
            · simpa [referenceRhs, -baseOperator_apply, projectedRhs, pressureCoefficient, rawVelocity, PartitionedCovariance.amplitude, hm] using
                hasDerivAt_const _ 0
            · simp [rawVelocity]
              refine ((nativeUnit_hasDerivAt j L (spatialMask_carrier L (copyPoint_time_pos j L n k hT) hm) (by
                have := abs_lt.mp hwin
                constructor <;> linarith)).const_smul (_ : ℝ)).congr_deriv ?_
              simp [referenceRhs, nativeUnit, projectedRhs, pressureCoefficient, inner_smul_right]
              module
          · have hz t : attachedRawVelocity j L (z.1,(z.2.1,t)) = 0 :=
              nativeExtension_outside _ hr
            simpa [referenceRhs, -baseOperator_apply, projectedRhs, pressureCoefficient, hz] using
              hasDerivAt_const _ 0) $ by
          simpa [copyAction, copyVelocity, unitAction, smul_smul, mul_comm]
            using (copy_shear_function j L n k _ hR hT).symm) i
      obtain ⟨hA,hP⟩ := coefficient_zero_germs j L n hc
      exact (principal_germ hA hP ..).eq_of_nhds.trans $ by simp

end ActualPrimaryDynamics

namespace ActualPrimaryBounds
open LabelSumBounds LinearWaveBounds.WaveCoefficients LocalizedWaveBounds NativeBandExtension SimilarityHomogeneity ActualPrimaryDynamics

theorem actual_input_cover (l : SignedLabel B N0) n {x}
    (hx : x ∈ fullStrip.domain) :
    (∃ k, x ∈ controlCell n (l, k)) ∨
      ((cutCoefficients l).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      ((cutCoefficients l).pressure n =ᶠ[𝓝 x] fun _ ↦ 0) := by
  refine or_iff_not_imp_left.2 fun hc ↦ ?_
  have hzero : GermEq x ((signedCoefficients l).amplitude n) 0 ∧
      GermEq x ((signedCoefficients l).pressure n) 0 := by
    rcases exists_or_forall_not (fun k ↦ (fullCopy l n k x).2 ∈ (clockWindow l.1).core) with ⟨k,hk⟩ | hk
    · have hout : (fullCopy l n k x).1 ∉ (preparedDomain B N0).carrier l.1 ∨
          chartQ h (fullCopy l n k x).1 ∉ Icc (1 / 2 : ℝ) 2 := by
        refine not_and_or.mp fun ⟨hd, hq⟩ ↦ hc ⟨k, ⟨?_, hd, hk⟩, hq⟩
        change chartQ h (nativeSlow l.1 (toAbsolute n x.1)) ∈ _ at hq
        rw [nativeSlow_toAbsolute_eq_slowChange] at hq
        exact near_of_closed_band l n hx hq
      have ht := (copyPoint_radial l n k hx).1
      obtain ⟨hv, hp⟩ := hout.elim
        (band_pair_zero_germ_cell _ slots.radius_pos radialVector temporalVector _ ht)
        (band_pair_zero_germ_factor _ _ _ _ l.2 $ factor_zero_germ_band _ _ ht ·)
      have hlim := (copyPoint_smooth l.2 l.1 n k).continuous.continuousAt (x := x)
      refine ⟨(amplitude_germ l.2 l.1 n k hk).trans ?_, (pressure_germ l.2 l.1 n k hk).trans ?_⟩ <;>
        filter_upwards [hlim.eventually hv, hlim.eventually hp] with y hy hy' <;>
        simp [copyAmplitude, copyPressure, attachedRawVelocity, attachedRawPressure, nativeExtension, extension,
          ← bandVelocity_eq, ← bandPressure_eq, hy, hy']
    · exact coefficient_zero_germs l.2 l.1 n hk
  refine ⟨hzero.1.mono fun _ hy ↦ ?_, hzero.2.mono fun _ hy ↦ ?_⟩ <;> simp [cutCoefficients, withCutoff, hy]
theorem uniform_of_control_local [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α} {F : SignedLabel B N0 → ℕ → WavePoint → E}
    (hloc : LocalWave fullStrip (controlCell) (fun n i ↦ fullEnvelope i.1 n) α fun n i ↦ F i.1 n)
    (hz : ∀ l n (x : WavePoint),
      ((cutCoefficients l).amplitude n =ᶠ[𝓝 x] fun _ ↦ 0) →
      ((cutCoefficients l).pressure n =ᶠ[𝓝 x] fun _ ↦ 0) → F l n =ᶠ[𝓝 x] fun _ ↦ 0) :
    UniformWaveClass fullStrip fullEnvelope α F :=
  hloc.of_copy_germs
    (fun _ _ _ ↦ mul_nonneg (sqrt_nonneg _) (fullEnvelope_nonneg ..)) fun ⟨n,l⟩ x hx ↦
      (actual_input_cover l n hx.1).imp
        (fun ⟨k, hk⟩ ↦ ⟨k, ⟨hx.1, hk⟩, .rfl⟩) (And.elim $ hz l n x)
theorem chart_curl_uniform : UniformWaveClass fullStrip
    (fullEnvelope (B := B) (N0 := N0)) (1 - kappa)
    $ fun l ↦ (cutCoefficients l).curlCorrection fullStrip $ directions B :=
  uniform_of_control_local
    (by convert! actual_local_inputs.curlCorrection_class (normalFloor_pos B N0)
          (fun _ _ _ _ ↦ actualFamily_normal_lower) inverse_carrier_local using 1; norm_num)
    fun l n _ ha hp ↦ (wave_outputs_zero_germs fullStrip _ ha hp).1
theorem chart_difference_uniform : UniformWaveClass fullStrip
    (fullEnvelope (B := B) (N0 := N0)) (1 - kappa)
    $ fun l n x ↦ (chartExact region l.2 l.1).amplitude n x -
      (cutCoefficients l).amplitude n x := by
  apply chart_curl_uniform.congr
  intro l n x _
  simp [chartExact, corrected, addAmplitude, cutCoefficients]
  rfl
theorem chart_good_uniform : UniformWaveClass fullStrip
    (fullEnvelope (B := B) (N0 := N0)) (1 - 3 * kappa)
    $ fun l ↦ chartGood region l.2 l.1 :=
  uniform_of_control_local
    (by convert! actual_local_inputs.retainedGood_class (by norm_num [kappa])
          (normalFloor_pos B N0) (fun _ _ _ _ ↦ actualFamily_normal_lower) inverse_carrier_local using 1; norm_num)
    fun _ _ _ ha hp ↦ (wave_outputs_zero_germs _ _ ha hp).2.2
theorem exact_block_uniform :
    (∀ i m, UniformWaveClass strip (ActualPrimaryBounds.envelope (B := B) (N0 := N0)) (1 / 2)
      $ fun l n x ↦ (blockOfCoefficients (chartExact region l.2 l.1) $ angularFrequency l).velocity n i m x) ∧
    (∀ m, UniformWaveClass strip (ActualPrimaryBounds.envelope (B := B) (N0 := N0)) 1
      $ fun l n x ↦ (blockOfCoefficients (chartExact region l.2 l.1) $ angularFrequency l).pressure n m x) :=
  ⟨fun i ↦ (((chart_cut_amplitude_uniform.add $ chart_curl_uniform.mono_exponent
          $ by norm_num [kappa]).clm $ proj i).precomp_linear zeroSection).conjugatePair 1,
    (chart_cut_pressure_uniform.precomp_linear zeroSection).conjugatePair 1⟩
end ActualPrimaryBounds
end

-- === NavierStokes.ActualInitialMean ===
namespace ActualInitialMean
open ActualInitialCoherence (seed primary initialized initialized_fields initialized_alias_lift initialized_aliasSlice)
open ActualInitialization (axial)
open Finset ActualPrimary ActualPrimaryCovariance ChartScales CommonBaseContext FinalSlowBase LabelSumBounds PhysicalMeanDomain PrimaryTargetBounds State StateMomentBalances WaveStateRegularity ActualPrimaryBounds GaugeMassPreservation
open ActualInitialCoherence (seed_primitive primary_primitive temporal_primitive rank_geometry_of_primitive)
open WeightedJets (zero weight_nonneg)
abbrev Index B N0 := Label B N0 × Fin 2
def strip : StripData MeanPoint :=
  nativeStrip nominal standardRegion
def slowStrip : StripData Plane :=
  localSlowStripData standardRegion.isOpen (bandJetScales outgoing.h_nonneg)
open ActualPrimaryCoherence.InitialBlocks
variable (B N0)
open CorrectionStep in
theorem initialized_meanGood n {x} (hT : 0 < x.1.2.1) i :
    (initialized B N0).meanGoodResidual (commonContext B) n x i =
      (initialized B N0).reducedMeanResidual (commonContext B) n x i -
        aliasSlice (initialized B N0) n x i := by
  obtain ⟨_, _, hb : (initialized B N0).errors.base = _, hg : (initialized B N0).errors.gaussian = fieldSum _ _, _⟩ := initialized_fields B N0
  have hc (l : Index B N0) : AngularContinuous $ chartExcluded l.2 l.1 :=
    gaussianBlock_represents l ▸ block_angularContinuous _
  refine meanGoodResidual_of_lift _ _ _ _ _
    (hb ▸ ActualBaseResidual.baseError_angular_continuous certificate modulation upper B n hT i)
    (hg ▸ continuous_finsetSum _ fun l _ ↦ hc l n x i) (initialized_alias_lift B N0) ?_
  funext n x i
  rw [hg]
  refine (realAngularMean_sum fun l _ ↦ hc l n x i).trans (sum_eq_zero fun l _ ↦ congrFun₃
    (show angularMeanVector (chartExcluded l.2 l.1) = 0 from gaussianBlock_represents l ▸ ?_) n x i)
  ext n x
  refine (realAngularMean_field _ _ _ (angularMode_ne_zero l n) x).trans ?_
  erw [ParticularWaveAssembly.pair_apply]
  simp
theorem tangent_angularSmooth :
    AngularSmooth
      (slowDomain standardRegion.carrier)
      $ tangentSum B N0 :=
  fun n i ↦ ContDiffOn.sum fun _ _ ↦ (contDiffOn_pi.mp (piece_tangentVelocity_smooth _ _ n) i).mono
      fun _ ↦ standardRegion.time_pos _
open HarmonicCalculus in
theorem tangentBlock_supported :
    SupportedOscillations slots (fun _ ↦ signedLabelOf) physicalWindow absoluteAuxiliary
      strip.domain (fun l : Index B N0 ↦ (tangentBlock l).oscillation) :=
  fun l n x hx θ i hn ↦ piece_support l n x hx θ $ subset_tsupport _ fun hz ↦ hn $ by
    simp_all [tangentBlock_represents, chartTangentVelocity, vectorMode, mode]

variable {B N0} in
abbrev covarianceContext (labels : ℕ → Finset (Index B N0)) :
    CovarianceContext strip (envelope (B := B) (N0 := N0)) where
  width := CoordinateAlgebra.D h
  exponent := h
  vr := radialVector
  vt := temporalVector
  slots := slots
  labels := labels
  label _ := signedLabelOf
  injective _ := signedLabelOf_injective.injOn
  level _ l _ := l.1.val.property.1
  window := physicalWindow
  window_continuous := physicalWindow_continuousOn
  auxiliary := absoluteAuxiliary
  envelope_nonneg l n x _ := fullEnvelope_nonneg l n (x, 0)
  envelope_le_one l n x _ := fullEnvelope_le_one l n (x, 0)

set_option maxHeartbeats 2000000 in
theorem covariance_bounds :
    (∀ i j, MeanClass strip 1 $ (seed B N0).covariance i j) ∧
      (∀ i j, MeanClass strip (3 / 2 - kappa)
        $ (seed B N0).covariance i j - tangentCovariance B N0 i j) :=
  by
    let L := activeLabels standardRegion B N0
    let b := @primaryBlock B N0
    let t := @tangentBlock B N0
    let d l := subBlock (b l) $ t l
    have hbt l : (b l).oscillation = chartVelocity standardRegion l.2 l.1 := (primaryBlock_represents l).1
    have hd l : (d l).oscillation = (b l).oscillation - (t l).oscillation :=
      subBlock_oscillation ⟨rfl, rfl, rfl⟩
    have hsB : SupportedOscillations slots (fun _ ↦ signedLabelOf) physicalWindow absoluteAuxiliary
        strip.domain fun l ↦ (b l).oscillation := fun l n x hx θ i hn ↦
      piece_support l n x hx θ $ chartVelocity_tsupport standardRegion l.2 l.1 n $ hbt l ▸ subset_tsupport _ fun he ↦ hn $ congrFun he i
    have bb l : (b l).BandLimited 1 := SignedWaveUpdate.coefficientBlock_band ..
    have bt l : (t l).BandLimited 1 := SignedWaveUpdate.coefficientBlock_band ..
    have htotal : fieldSum L (fun l ↦ (t l).oscillation) + fieldSum L (fun l ↦ (d l).oscillation) =
        (seed B N0).oscillation := by
      rw [← fieldSum_add]
      congr 1
      funext l
      rw [hd, ← hbt]
      abel
    constructor
    · intro i j
      have h := (covarianceContext L).covariance bb
        (fun _ ↦ ⟨rfl, rfl, rfl⟩) exact_block_uniform.1 exact_block_uniform.1 angularMode_ne_zero hsB hsB i j
      rwa [congrArg (fieldSum L) $ funext hbt, add_halves] at h
    intro i j
    have hc := (covarianceContext L).increment (by norm_num [kappa]) bt (fun l ↦ subBlock_band (bb l) $ bt l)
      (fun _ ↦ ⟨rfl, rfl, rfl⟩) tangent_block_uniform.1 (fun i m ↦ (((chart_difference_uniform.clm $ .proj i).precomp_linear HarmonicWaveInteraction.zeroSection).conjugatePair 1 m).congr_values fun _ _ ↦ UniformBlockBounds.pair_sub_apply ..) angularMode_ne_zero (tangentBlock_supported B N0) (funext hd ▸ hsB.sub $ tangentBlock_supported B N0) i j
    rw [SignedMeanGain.covarianceIncrement, htotal, congrArg (fieldSum L) $ funext tangentBlock_represents, show (1 / 2 : ℝ) + (1 - kappa) = 3 / 2 - kappa by ring] at hc
    exact class_congr hc fun _ _ _ ↦ rfl
theorem startup_operator_bounds :
    OperatorBounds strip (commonContext B).operators kappa :=
  context_operator_bounds certificate modulation upper B standardRegion $ index_le_native h

open BaseStressClasses in
theorem reconstructed_bounds :
    MeanClass strip (1 - kappa) ((seed B N0).gr $ commonContext B) ∧
    MeanClass strip (1 - kappa) (primary B N0).pressure ∧
    MeanClass strip (1 - kappa) ((primary B N0).thetaResidual $ commonContext B) ∧
    MeanClass strip (1 - kappa) ((primary B N0).axialResidual $ commonContext B) ∧
    CumulativeBounds strip (primary B N0) := by
  let ho := startup_operator_bounds B
  have hW := (covariance_bounds B N0).1
  have hs := (((virtualStress_sub_leading_meanClass certificate modulation upper B standardRegion).mono_exponent one_le_two).add $ leadingVirtualStress_meanClass certificate modulation profile.fullTrueCone standardRegion).congr_values fun _ _ ↦ sub_add_cancel _ _
  obtain ⟨-, h1, h2⟩ := zeroMean_gr (commonContext B) (primary B N0) rfl
  have hgr : MeanClass strip (1 - kappa) $ (seed B N0).gr $ commonContext B :=
    (zeroMean_gr (commonContext B) (seed B N0) rfl).1 ▸ (((ho.radialDiv (hW 0 0) 1).add $ (ho.dz $ hW 2 0).mono_exponent
      $ by norm_num [kappa]).sub $ (ho.inv_mul $ hW 1 1).mono_exponent $ by norm_num [kappa]).neg
  have hp : MeanClass strip (1 - kappa) (primary B N0).pressure := by
    simpa using!
      meanClass_meanPressure commonGauge.inner_lt_outer
        (radialExponent_pos outgoing.h_nonneg) ((seed_primitive B N0).source $ leftRadius_pos nominal) hgr commonGauge.frequency fun _ ↦ commonGauge.radialDirection
  exact ⟨hgr, hp, h1 ▸ ((ho.radialDiv (hW 0 1) 2).add $ (ho.dz $ hW 2 1).mono_exponent
      $ by norm_num [kappa]).sub (ho.radialDiv (hs.clm $ .fst ..) 2), h2 ▸ ((ho.radialDiv (hW 0 2) 1).add $
      (ho.dz $ ((hW 2 2).mono_exponent $ by norm_num [kappa]).add hp).mono_exponent
        $ by norm_num [kappa]).sub (ho.radialDiv (hs.clm $ .snd ..) 1),
    ⟨⟨zero $ weight_nonneg hp, zero $ weight_nonneg hp, zero $ weight_nonneg hp⟩, hp.mono_exponent $ by norm_num [kappa]⟩⟩

abbrev stageStream B (u : State MeanPoint) :=
  temporalPotential commonGauge h (index h) (commonContext B) u +
    rankPotential commonGauge rankData (commonContext B)
      (temporalStageState commonGauge h (index h) axial (commonContext B) u)

open PressureStream GaugeMomentBalances MeanStateRegularity MovingMomentBounds LocalSignedRequest CorrectionStep SignedMeanGain Operators in
theorem initial_bounds :
    CumulativeBounds strip (initialized B N0) ∧
      MeanResidualBounds strip (1 / 5) (commonContext B) (initialized B N0) ∧
      DefectBounds slowStrip (1 / 5) (commonContext B) (initialized B N0) ∧
      ZeroMassesOn standardRegion.carrier (initialized B N0) ∧
      MeanClass strip (1 - kappa) (stageStream B $ primary B N0) := by
  let P := primary_primitive B N0
  let a := leftRadius_pos nominal
  let e := radialExponent_pos outgoing.h_nonneg
  let T := temporal_primitive B N0
  let c := commonContext B
  let u := seed B N0
  let o := c.operators
  let P0 := seed_primitive B N0
  let ho := startup_operator_bounds B
  have hW i j := ((covariance_bounds B N0).1 i j).mono_exponent (β := 1 - kappa) $ by norm_num [kappa]
  have hr j := (P0.covariance 0 j).smooth
  have hs := tangent_angularSmooth B N0
  have hO := slowDomain_open standardRegion.isOpen
  have ht := bilinearCovariance_smooth hO hs hs 0
  have hv := tangent_virtual_bar_meanClass B N0
  have key {A T k} i
      (hA : SmoothOn (slowDomain standardRegion.carrier) A)
      (hT : MovingField standardRegion commonGauge.inner commonGauge.outer T)
      (hm : MeanClass standardStrip 2 $ meanBar (tangentCovariance B N0 0 i) - meanBar T)
      (haxial : MeanClass strip (1 - kappa) A) :
      MeanClass strip (149 / 100) (meanBar $ o.radialDiv k (u.covariance 0 i) + o.dz A - o.radialDiv k T) := by
    have hflux : MeanClass strip (3 / 2 - kappa) $ meanBar (u.covariance 0 i) - meanBar T :=
      class_congr ((meanClass_liftedTorusAverage ((hr i).add (ht i).neg) $
          (covariance_bounds B N0).2 0 i).add $ hm.mono_exponent $ by norm_num [kappa]) fun n x hx ↦ by
        change _ = meanBar (_ - _) n x + _
        rw [meanBar_sub_on (hr _) (ht _) n ((nativeStrip_mem nominal standardRegion x).mp hx).1]
        simp [tangentCovariance, u]
    have hA' := hA.dz hO o
    refine class_congr (((ho.radialDiv hflux k).mono_exponent $ by norm_num [kappa]).add
      $ (meanClass_liftedTorusAverage hA' $
        ho.dz haxial).mono_exponent $ by norm_num [kappa]) ?_
    rintro n x ⟨hx, -⟩
    have ops {f} (hf : MovingField standardRegion commonGauge.inner commonGauge.outer f) :=
      And.intro (meanBar_radialDiv_on standardRegion.isOpen P0.operators.regular.radius_eq
          (fun _ _ _ ↦ rfl) hf.smooth hf.periodic k n hx) $ And.intro
        ((liftedTorusAverage_contDiffOn standardRegion.isOpen $ hf.smooth n).contDiffAt_open
          hO hx).diffAt
        (DefectIncrementBounds.GaugeShell.radialDiv (MovingField.regular hf) (shellChart _ a _) P0.operators.regular
            Bool.false_ne_true.elim k).1
    obtain ⟨hRe, hRd, hRr⟩ := ops $ P0.covariance 0 i
    obtain ⟨hTe, hTd, hTr⟩ := ops hT
    rw [meanBar_sub_on (hRr.add hA') hTr n hx, meanBar_add_on hRr hA' n hx, hRe, hTe]
    simp [radialDiv, dr, graphDerivative, Pi.sub_apply]
    erw [fderiv_sub hRd hTd]
    simp
    ring
  obtain ⟨-, e1, e2⟩ := zeroMean_gr c (primary B N0) rfl
  obtain ⟨hgr, hp, hth0, hz, hc⟩ := reconstructed_bounds B N0
  obtain ⟨_, _, hr, hdef, hth'0, hz', hd⟩ := meanStages_constructed
    commonGauge h _ axial _ _
    standardRegion a e
    (div_pos (edgeExponent_pos nominal) $ by norm_num) zero_lt_one
    _ bandGrowth (bandJetScales outgoing.h_nonneg) commonGauge_length
    (τ := 1 / 5)
    rfl (by norm_num [kappa]) (by norm_num [kappa]) (by norm_num [kappa]) (by norm_num [kappa])
    outgoing.h_nonneg (le_max_right 1 $ S ·)
    _ (native_le_index_add h outgoing.h_nonneg) rfl (fun _ ↦ rfl)
    ho
    (context_base_bounds certificate modulation upper B standardRegion $ index h)
    hc P (by tauto) (by tauto) hth0 hz
    (e1 ▸ key 1 (P0.covariance 2 1).smooth P0.virtualTheta hv.1 (hW 2 1))
    (e2 ▸ key 2 ((P0.covariance 2 2).smooth.add (P.pressure a e commonGauge_length rfl).smooth) P0.virtualAxial hv.2
      ((hW 2 2).add hp)) (by
    let H := P0.source a
    have W := P0.covariance
    have G := radialMoment_mem (radii_ordered nominal) H.smooth H.supported hgr
    have hm : (seed B N0).mean = ⟨0, 0, 0⟩ := rfl
    intro i
    unfold primary
    fin_cases i
    all_goals simp [debt, thetaDefect, axialDefect, thetaAxial, axialAxial,
      reconstructState, hm]
    exacts [hm ▸ G 0, radialMoment_mem (radii_ordered nominal) (W 2 1).smooth (W 2 1).supported
        (hW 2 1) 2,
      (radialMoment_mem (radii_ordered nominal) (W 2 2).smooth (W 2 2).supported
        (hW 2 2) 1).sub $ hm ▸ Class.smul (G 2) _])
    (rank_geometry_of_primitive T) rankAmplitude_pos.ne'
    active_left_before_rank rank_before_active_right
  refine ⟨{ hr with }, ⟨class_congr (hth'0.mono_exponent $ by norm_num) ?_, class_congr (hz'.mono_exponent $ by norm_num) ?_⟩, hdef, by
    have ht := P.theta a
    have hz := P.axial_reconstructed a e commonGauge_length rfl
    refine rankStage_zeroMassesOn a (rank_geometry_of_primitive T)
      T.mean.regular axial $
      temporalStage_zeroMassesOn _ _ a e commonGauge_length _ _ _ _ _
        (fun _ ↦ ?_) (fun _ ↦ ?_) ht.smooth hz.smooth ht.periodic hz.periodic hz.supported ?_
    all_goals simp [ZeroMassesOn, primary, reconstructState, State.meanAng, State.meanAx, seed,
      radialMoment, pressureMass, torusAverage, TorusAverages.squareAverage]
    all_goals exact continuousOn_const, hd⟩
  all_goals
    intro n x hx
    dsimp only
    rw [initialized_meanGood B N0 n (nativeStrip_time hx), initialized_aliasSlice]
    simp [temporalAliasState, pressureAliasState, initialized, reducedMeanResidual]
    rfl
theorem initial_cumulative_bounds : CumulativeBounds strip $ initialized B N0 :=
  (initial_bounds B N0).1
theorem initial_stream_class :

    MeanClass strip (1 - kappa) $ stageStream B $ primary B N0 :=
  (initial_bounds B N0).2.2.2.2
end ActualInitialMean

-- === NavierStokes.ActualSignedStageControls ===
namespace ActualSignedStageControls
open ActualPrimaryBounds BaseChartJets ChartScales CoordinateAlgebra GaussianTailFlat LocalSignedRequest PhysicalParticularWave PrimaryPulseBounds Real SignedWaveUpdate SquaredPartition ActualPhaseDefect ContinuousLinearMap MeanStateRegularity.MovingField NativeBandExtension FrameCopy PrimaryGeometryAssembly ActualPrimary ActualSignedControl ActualPrimaryDynamics PhaseJetBounds WeightedJets PhysicalGraphBounds Domain.Jets HarmonicCalculus BaseStressClasses Scaling NativePrincipalEquations ParticularWaveBounds AlignedProfileSpectralCone JetBounds HarmonicWaveInteraction MeanStateRegularity PrimaryODE.FrameData MeanChartCompatibility SimilarityHomogeneity PrimaryTargetBounds
open ActualSignedGeometry (dyadic_ratioPower_le powerBound powerBound_one sqrt_S_window clockDiv_apply actualTarget_jets)
variable {B N0 : ℕ}
abbrev directions := commonDirections
variable (l : SignedLabel B N0) (n) (k : Frequency)
def coefficientScale :=
  PhysicalSignedWave.coefficientScale (epsilon h n)
    (epsilon h $ cellBand l.1)
    $ velocityWeight h (Q n)
      $ Q $ cellBand l.1
def normalScale :=
  normalWeight (Q n)
    (Q $ cellBand l.1) (carrier h n)
    $ carrier h $ cellBand l.1
abbrev clockScale := ActualPrimaryDynamics.clockScale l.1 n
section
variable (k : Frequency) (n : ℕ) (x)
def matrix : Mat2 :=
  covariance B N0 l.1 (fullCopy l n k x).1
def target : Vec2 :=
  coefficientScale l n ^ 2 •
    (actualTarget modulation (fullCopy l n k x).1)
def mask := spatialMask l.1 (fullCopy l n k x).1
def fundamental : Space :=
  normalizedPulse ((signedPhase l).frame l.1)
    ((signedPhase l).lam l.1) ((signedPhase l).u l.1)
    ((signedPhase l).L l.1) $ pulseCoordinates l.1 $ fullCopy l n k x
def normalMotion : Space :=
  (normalScale l n * clockScale l n) • (signedPhase l).phase.velocity l.1
    (PhaseCalculus.clockReadout $ fullCopy l n k x)
def action : LinR Space Space :=
  clockScale l n • baseOperator
    ((signedPhase l).phase.F l.1 (fullCopy l n k x).1)
    $ (signedPhase l).phase.shear l.1 $ PhaseCalculus.clockReadout $ fullCopy l n k x
def cutoff :=
  PartitionedCovariance.cutoff slots.radius (fullCopy l n k x).2.1 *
    gaussian l.1 (fullCopy l n k x)
end
def parameters : CorrectionStep.PeriodizedSignedParameters MeanPoint Frequency where
  base := signedCoefficients l
  directions := directions B
  matrix := matrix l
  target := target l
  mask := mask l
  fundamental := fundamental l
  normalMotion := normalMotion l
  action := action l
  cutoff := cutoff l
  angularFrequency _ := angularMode
    (choice B N0).prepared l.2 l.1
  column := l.2
theorem coefficientScale_pos :
    0 < coefficientScale l n := by
  simp [coefficientScale, PhysicalSignedWave.coefficientScale, epsilon_pos, velocityWeight, ratioPower_pos, Q_pos]
abbrev PulseLabel := SignedLabel
def slowJetDomain : Domain (PulseLabel B N0) SlowPoint :=
  { reducedSlowDomain paddedRegion with
    growth l p := (nativeStrip nominal paddedRegion).growth (cellBand l.1) (p, 0)
    scale_le_growth l _ _ := (le_max_right 1 $ S $ cellBand l.1).trans
      ((nativeStrip nominal paddedRegion).slow_le_growth _ _) }
def coefficientLower :=
  (1 / powerBound (A h)) *
    (1 / powerBound (-(h / 2)))
theorem coefficientLower_pos : 0 < coefficientLower := by
  unfold coefficientLower powerBound
  positivity
def cells : Cells WavePoint Frequency :=
  (ActualPrimaryBounds.copyCells l).preimages (fun _ ↦ continuous_fst)
def nativeTime x :=
  (pulseCoordinates l.1 $ fullCopy l n k x).2
theorem nativeTime_smooth :
    Sm $ nativeTime l n k := (fullCopy_smooth l n k).snd.snd.div_const _
theorem cutoff_support :
    support (cutoff l k n) ⊆ (cells l).carrier n k := by
  intro x hx
  obtain ⟨hu, hg⟩ := mul_ne_zero_iff.mp hx
  obtain ⟨htlo, hthi⟩ := abs_lt.mp $ not_le.mp fun hn ↦ hg $ profile_zero (v := nativeTime l n k x) hn
  have htime : nativeTime l n k x ∈ Icc 0 1 := by constructor <;> linarith
  exact ⟨Ioo_subset_Icc_self $ (PartitionedCovariance.cutoff_support slots.radius_pos).subset hu, by
    simpa [le_div_iff₀, div_le_one, (phases B N0 0).L_pos, nativeTime, clockDiv_apply]
      using! htime⟩
theorem cutoff_zero_germ_outside_time
    {x} (hx : nativeTime l n k x ∉ Icc (1 / 10 : ℝ) (9 / 10)) :
    cutoff l k n =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(profile_eventually_zero $ by
      grind).comp_tendsto (nativeTime_smooth l n k).continuous.continuousAt] with y hy
  exact mul_eq_zero_of_right _ hy
export ActualPrimaryBounds (fullStrip)
def envelope : ℕ → WavePoint → ℝ :=
  fullEnvelope l
def phaseCell : Set WavePoint :=
  {x | x ∈ controlCell n (l, k) ∧
    nativeTime l n k x ∈ Icc (1 / 10 : ℝ) (9 / 10)}
abbrev RequestJets (β : ℝ) (request : ℕ → WavePoint → Vec2) : Prop :=
  MeanClass fullStrip β request
theorem requestJets_from_residuals (G : SignedMeanGain.Geometry) (hs : G.strip = ActualPrimaryBounds.strip)
    (c : Context MeanPoint) u α
    (H : PrimitiveData G.region G.pa G.pb c u)
    (hfixed : reconstructState G.gauge c u = u)
    (hth2 : MeanClass G.strip α $ u.thetaResidual c)
    (hz : MeanClass G.strip α $ u.axialResidual c) :
    RequestJets (α - 1) (fullRequest G.strip G.patch G.coord c u) := by
  have ht := H.theta G.a_pos
  have hz' := H.axial G.a_pos $ by
    simpa [G.inner_eq, G.outer_eq] using (show PrimitiveData G.region G.inner G.outer c u by
    simpa [G.inner_eq, G.outer_eq]).pressure G.inner_pos G.exponent_pos
      G.length_eq $ congrArg State.pressure hfixed
  refine WeightedJets.pi fun q ↦ ?_
  have h : MeanClass G.strip α fun n x ↦ requestedStress G.patch G.coord c u n x q := by
    fin_cases q
    · exact meanClass_physicalBarSigma 2 ht.smooth (movingSupport ht) hth2
    · exact meanClass_physicalBarSigma 1 hz'.smooth (movingSupport hz') hz
  rw [show fullStrip = productStrip G.strip from hs ▸ rfl]
  simpa [fullRequest, rpow_neg_one, sub_eq_add_neg] using! (h.band_smul $ bandBound_rpow G.strip (-1)).precomp_linear meanProjection
section
variable (l : PulseLabel B N0)
def nativeUnit : SlowPoint × ℝ → Space :=
  normalizedPulse ((signedPhase l).frame l.1)
    ((signedPhase l).lam l.1) ((signedPhase l).u l.1)
    $ (signedPhase l).L l.1
end
variable {l n k x} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w}
section
variable (hc : x ∈ phaseCell l n k)
include hc
theorem phaseCell_time : nativeTime l n k x ∈ Ioo 0 1 :=
  Icc_subset_Ioo (by norm_num) (by norm_num) hc.2
theorem phaseCell_near : near l n := hc.1.1.1
theorem coefficientScale_bounds :
    coefficientLower ≤ coefficientScale l n ∧
      coefficientScale l n ≤ powerBound (A h) * powerBound (-(h / 2)) := by
  unfold coefficientScale PhysicalSignedWave.coefficientScale
  rw [mul_div_assoc, ← inv_div_inv]
  simp only [epsilon, sqrt_eq_rpow, ← rpow_mul, mul_one_div, ← rpow_neg, (Q_pos _).le]
  apply (ActualSignedGeometry.coefficientScale (fun _ _ ↦ id) h).bounds l n (near_distance $ phaseCell_near hc)
theorem covariance_margins (hx : x ∈ fullStrip.domain) :
    (1 / 5 : ℝ) ^ 2 * (choice B N0).detGap ≤
      |(normalizedMatrix (sqrt $ fullStrip.slow n) $ matrix l k n x).det| ∧
    (∀ j, coefficientLower ^ 2 * (choice B N0).inverseLower * fullStrip.zeta x ≤
      SmoothCovariance.weights (matrix l k n x) (target l k n x) j) := by
  have hz := covariance_bounds B N0 _ _
    (let ⟨ht, hR, hX, _⟩ := radialInterior_spec nominal $ copyPoint_radial l n k hx
     reference_of_coordinates ht hR.le hc.1.2 $ Ioo_subset_Icc_self hX) hc.1.1.2.1
  erw [copyPoint_weight l n k hx] at hz
  have hn := phaseCell_near hc
  have hband := Nat.one_le_ofNat.trans $ label_large l
  have hrat := max_eq_right (S_ge_one hn.1) ▸ (near_distance hn).elim (sqrt_S_window hn.1 hband)
  simpa using! rescale_margins hz (one_le_sqrt.mpr $ S_ge_one hband)
    (choice B N0).detGap_pos.le (choice B N0).inverseLower_pos.le (fullStrip.zeta_nonneg x hx)
    coefficientLower_pos (coefficientScale_bounds hc).1 (by norm_num) hrat.1
end

private theorem phaseReadout_jets {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {V : Domain (SignedLabel B N0) D} {v} {u : SignedLabel B N0 → D → E}
    (hf : V.Jets v u) {R M}
    (hR : ∀ l, ‖R l‖ ≤ M)
    (h : ∀ i x, x ∈ fullStrip.domain ∧ x ∈ phaseCell i.2.1 i.1 i.2.2 →
      let y := copyReadout meanProjection R i x
      y ∈ V.carrier i.2.1 ∧ V.growth i.2.1 y ≤ 25 * fullStrip.growth i.1 x ∧ v i.2.1 y ≤ w i.2.1 i.1 x) :
    UniformLocalJets fullStrip w 0 phaseCell fun l n k x ↦ u l (R l (fullCopy l n k x)) :=
  copyReadout_jets hf (·.2.1)
    (L := meanProjection) (norm_fst_le ..) hR
    (fun i x hx ↦ ⟨phaseCell_near hx.2, fullStrip.slow_le_growth i.1 x, (h i x hx).1, trivial⟩)
    (fun i x hx ↦ (h i x hx).2.1)
    fun _ i x hx ↦ by simpa using! (h i x hx).2.2

theorem mask_local_jets :
    UniformLocalJets fullStrip 1 0 (@phaseCell B N0) fun l n k ↦ mask l k n :=
  (polynomial_on_control ((show PolynomialJets slowJetDomain (spatialMask ·.1) from
    congr
      ((bandMask_jets (half_pos paddedRegion.qlo_pos) $ native_geometry_on nominal paddedRegion
          (V := slowJetDomain.carrier) fun _ ↦ inter_subset_right).mul_unit $
        nativeMask_jets _ (cellBand ·.1) (label ·.1 |>.2)
          fun _ ↦ rfl)
      fun l p _ ↦ by
        simpa [normalizedCoordinates_eq, chartQ] using (spatialMask_eq l.1 p).symm).lift_slot
    fun l ↦ (signedPhase l).openV l.1)).restrict_patch id fun _ _ hx ↦ hx.1
def nativeCovariance (B N0 : ℕ) :
    SignedCopyBounds.NativeCovariance fullStrip
      (fun n (i : CopyIndex B N0) ↦ phaseCell i.1 n i.2)
      (uncurry matrix) (uncurry target) := {
  matrix_jets r c := (polynomial_on_control (((primaryCovariance_entry_polynomial (preparedPrefactor_jets _ _ _ _)
      (phases B N0 · |>.pulse_jets) (phases B N0 · |>.lam_pos) (phases B N0 · |>.u_pos)
      (phases B N0 · |>.L_pos) r c).restrict_reindex (V := slowJetDomain) Prod.fst (fun _ ↦ le_rfl)
      fun _ _ hp ↦ hp.1).lift_slot fun l ↦ (signedPhase l).openV l.1)).restrict_patch id fun _ _ hx ↦ hx.1
  target_jets q := by
    simpa only [zero_add] using! (local_constant (K := fun n (i : CopyIndex B N0) ↦ phaseCell i.1 n i.2)
        (r := fun n i ↦ coefficientScale i.1 n ^ 2) (sq_nonneg _) fun n i x _ hx ↦ by
          simpa using pow_le_pow_left₀ (coefficientScale_pos _ _).le (coefficientScale_bounds hx).2 2).coefficient_smul
      ((phaseReadout_jets (w := fun _ _ ↦ fullStrip.zeta) (V := slowJetDomain)
        (actualTarget_jets profile.fullTrueCone (fun _ ↦ inter_subset_right)
          fun _ _ hp ↦ (edgeInverse_bounds nominal paddedRegion hp.2 _).2)
        (fun _ ↦ norm_fst_le ..) fun i _ ⟨hx, hc⟩ ↦ ⟨(control_maps hx hc.1).1,
          copyPoint_growth (phaseCell_near hc) i.2.2 hx, (copyPoint_weight _ _ i.2.2 hx).le⟩).clm $
        PiLp.proj 2 (fun _ ↦ ℝ) q)
  zeta_pos x hx := nativeStrip_zeta nominal region x.1 ▸
    (radialInterior_spec nominal ⟨nativeStrip_time hx, ((nativeStrip_mem nominal region x.1).mp hx).2⟩).2.2.2
  determinantGap := _
  primaryLower := _
  gap_pos := mul_pos (by norm_num) (choice B N0).detGap_pos
  lower_pos := mul_pos (sq_pos_of_pos coefficientLower_pos) (choice B N0).inverseLower_pos
  determinant _ _ _ hx hc := (covariance_margins hc hx).1
  lower _ _ _ hx hc := (covariance_margins hc hx).2 }
theorem fundamental_local_jets :
    UniformLocalJets fullStrip (@envelope B N0) 0 phaseCell
      fun l n k ↦ fundamental l k n :=
  phaseReadout_jets
    (show (signDomain _).Jets _ nativeUnit from
      stack_finite fun j ↦ of_envelope (phases B N0 j).pulse_jets)
    (pulseCoordinates_norm_le ·.1)
    fun ⟨n,l,k⟩ x ⟨_, hc⟩ ↦ ⟨⟨hc.1.1.2.1, phaseCell_time hc⟩,
      ((le_max_right 1 _).trans (near_growth_le $ phaseCell_near hc)).trans $
        mul_le_mul_of_nonneg_left (fullStrip.slow_le_growth n x) $ by norm_num,
      by simp [envelope, fullEnvelope, envelope_copy l n (phaseCell_near hc) hc.1.1.2.2, ActualPrimaryBounds.pulseEnvelope,
        length_sign, mul_div_cancel₀ _ ((phases B N0 0).L_pos l.1).ne', clockDiv_apply]⟩

theorem cutoff_local_jets :
    UniformLocalJets fullStrip (fun _ _ _ ↦ 1) 0
      (phaseCell (B := B) (N0 := N0)) fun l n k ↦ cutoff l k n := by
  let L := (fst ℝ ℝ ℝ).comp $ snd ℝ SlowPoint Plane
  have h := gridMask_smooth slots.radius 0
  simpa using! phaseReadout_jets
    (of_envelope $ (affine_profile (p := 0)
        h
        (compactSupport_bound h
          $ gridMask_compactSupport slots.radius slots.radius_pos 0)
        (fun _ ↦ L) 0 (le_max_left 1 ‖L‖) fun _ _ _ ↦ by simp).mul_unit gaussian_polynomial) (fun _ ↦ norm_id_le)
    fun _ _ ⟨hx, hc⟩ ↦ ⟨copyPoint_radial _ _ _ hx, copyPoint_growth (phaseCell_near hc) _ hx, le_rfl⟩
variable {β request} in
theorem raw_coefficients_jets
    (hR : RequestJets β request) :
    UniformLocalJets fullStrip
      (fun (l : SignedLabel B N0) n ↦ fullStrip.waveWeight (envelope l n)) (β + 1 / 2) phaseCell
      (fun l n k ↦ (((parameters l).copyData strip request).raw k).amplitude n) ∧
    UniformLocalJets fullStrip
      (fun (l : SignedLabel B N0) n ↦ fullStrip.waveWeight (envelope l n)) (β + 1) phaseCell
      (fun l n k ↦ (((parameters l).copyData strip request).raw k).pressure n) := by
  have hh :=
    SignedCopyBounds.signedVector_jets
      (nativeCovariance B N0) (R := fun _ ↦ request) (fun q ↦ (hR.restrict_patch Prod.fst).clm (proj q)) mask_local_jets fundamental_local_jets
  have hclock : UniformLocalJets fullStrip 1 0 (@phaseCell B N0) fun l n _ _ ↦ clockScale l n := by
    refine local_constant (zero_le_one.trans $ powerBound_one (1 + h)) fun n i _ _ hc ↦ ?_
    simp [clockScale, clockWeight, abs_of_pos, ratioPower_pos, Q_pos]
    exact (near_distance $ phaseCell_near hc).elim (dyadic_ratioPower_le · · _)
  have haction : UniformLocalJets fullStrip 1 0 (@phaseCell B N0) fun l n k ↦ action l k n := by
    simpa using! hclock.coefficient_smul $
      (polynomial_on_control $ (((phase_base_polynomial (D := reducedSlowDomain paddedRegion)
        (fun _ ↦ rfl) fun _ ↦ inter_subset_left).1.lift_slot fun l ↦ (signedPhase l).openV l.1).prodMk
        (native_phase_jets paddedRegion).2.2).clm baseOperatorFamily).restrict_patch id fun _ _ hx ↦ hx.1
  refine ⟨(stack_finite fun j ↦ (hh j).clm complexify).reindex fun i ↦ (i, i.2.1.2), ?_⟩
  have h := (stack_finite fun j ↦ projectedPressure
      (chart_normal_local.restrict_patch id fun _ ↦ inter_subset_left)
      (by simpa only [zero_add] using! ((normalScale_local (K := fun n i ↦ phaseCell i.1 n i.2)
            fun _ _ _ ↦ phaseCell_near).coefficient_smul hclock).coefficient_smul
            ((polynomial_on_control (native_phase_jets paddedRegion).2.1).restrict_patch id fun _ _ hx ↦ hx.1)) haction
      (hh j) (zero (hh j).weight_nonneg) (inverse_carrier_band.jets Prod.fst _)
      (normalFloor_pos B N0) fun i _ hx ↦ chart_normal_lower_on (i := i.2) hx.2.1.1).reindex fun i ↦ (i, i.2.1.2)
  simpa only [one_mul, ← neg_add_rev, add_assoc, add_halves] using! h

theorem raw_tangent_germ request
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    (fun y ↦ normalDot ((signedCoefficients l).normal fullStrip (directions B) n y)
      $ (((parameters l).copyData strip request).raw k).amplitude n y)
      =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [normal_eq_copy_germ l.2 l.1 n region k (nativeStrip_radius hx) (nativeStrip_time hx) $ hc.1.1.2.2,
    (fullCopy_smooth l n k).continuous.fst.continuousAt.eventually $
      (preparedDomain B N0).isOpen l.1 |>.mem_nhds $ hc.1.1.2.1,
    (nativeTime_smooth l n k).continuous.continuousAt.eventually $ isOpen_Ioo.mem_nhds $ phaseCell_time hc]
    with y hy hyp hyt
  erw [normalDot_complexify, inner_smul_right, hy, inner_smul_left,
    ← (signedPhase l).frame_normal l.1 (z := (_, _)) ⟨hyp, (signedPhase l).interval l.1 $ by
      simpa [le_div_iff₀, div_le_one, (phases B N0 0).L_pos, length_sign, nativeTime,
        clockDiv_apply] using Ioo_subset_Icc_self hyt⟩,
    show (parameters l).fundamental k n y = _ from nativeUnit_eq _ _ _, ambient_tangent]
  simp
theorem raw_principal_zero {β request}
    (hR : RequestJets β request)
    (hfrozen : FrozenAlong (directions B).fast request)
    (hx : x ∈ fullStrip.domain) (hc : x ∈ phaseCell l n k) :
    (((parameters l).copyData strip request).raw k).principal
      fullStrip (directions B) n x = 0 := by
  refine signed_coefficients_principal_at _ _
    _ n ((SignedCopyBounds.signedScalar_jets (nativeCovariance B N0) (R := fun _ ↦ request)
      (fun q ↦ (hR.restrict_patch Prod.fst).clm (proj q)) mask_local_jets _).smoothAt (n, l, k) x ⟨hx, hc⟩).diffAt
    (fundamental_local_jets.smoothAt (n, l, k) x ⟨hx, hc⟩).diffAt
    ?_ ?_ hfrozen ?_ (carrier_frequency_pos $ fullStrip.epsilon_pos n).ne'
    (unitPulse_ode _ _ n region k (nativeStrip_radius hx) (nativeStrip_time hx) hc.1.1.2.1 (phaseCell_time hc) hc.1.1.2.2)
    (unitPulse_action _ _ n k (nativeStrip_radius hx) $ nativeStrip_time hx)
  all_goals
    intro n x t
    simp [parameters, matrix, target, mask, show (directions B).fast = (((0, 0), temporalVector), 0) from rfl, ActualPrimaryDynamics.copyPoint, chartCopyPoint, nativeSlow_apply, meanChart_apply]
end ActualSignedStageControls

-- === NavierStokes.ActualInitialExcluded ===
namespace ActualInitialExcluded
open ActualPrimary hiding covariance_bounds
open Real BaseChartJets ChartScales LabelSumBounds PrimaryTargetBounds GaussianTailFlat GaugeExcludedBounds ActualPrimaryBounds ActualPrimaryDynamics ActualSignedGeometry ActualInitialCoherence GaugeAliasDecay WeightedJets PeriodicPhaseAssembly HarmonicWaveInteraction HarmonicSourceSupport NativeBandExtension CommonBaseContext
open ActualInitialMean (startup_operator_bounds covariance_bounds initial_cumulative_bounds reconstructed_bounds)
variable {B N0 : ℕ} (l : SignedLabel B N0) {x : MeanPoint} (n)
def nativeGaussian (x : MeanPoint)
 :=
  rDeriv (gaussian l.1) x (0, (0, 1)) •
    complexify (ActualPrimary.attachedRawVelocity l.2 l.1 x)
theorem nativeGaussian_core (hx : nativeGaussian l x ≠ 0) : x.2 ∈ (clockWindow l.1).core :=
  attachedRawVelocity_core l.2 $ by
    unfold nativeGaussian at hx
    aesop
def gaussianLengthLower := 2 * slots.radius / 25
theorem gaussianLengthLower_pos : 0 < gaussianLengthLower := div_pos (mul_pos two_pos slots.radius_pos) $ by norm_num
theorem gaussianLength_near (hn : near l n) :
    gaussianLengthLower * S n ≤ (phases B N0 0).L l.1 := by
  have hl : 2 * slots.radius * S (cellBand l.1) ≤ (phases B N0 0).L l.1 :=
    (slotLength_bounds slots.radius_pos outgoing.h_pos.le $ label_large l).1
  unfold gaussianLengthLower
  nlinarith [mul_le_mul_of_nonneg_left (S_window_le (show 1 ≤ cellBand l.1 by grind [cellBand]) (near_distance hn).1) slots.radius_pos.le]
def gaussianRate B N0 :=
  ActualGaussianCoverage.gaussianRate (preparedFor B N0).M⁻¹
    (preparedFor B N0).u
theorem gaussianRate_pos B N0 : 0 < gaussianRate B N0 :=
  prepared_gaussian_rate_pos $ preparedFor B N0
theorem nativeEnvelope_gaussian {v}
    (hv : v ∈ Icc 0 ((phases B N0 0).L l.1)) :
    pulseEnvelope l v ≤ exp (-gaussianRate B N0 *
      (v / (phases B N0 0).L l.1 - 1 / 2) ^ 2 *
        ((phases B N0 0).L l.1)) := by
  let P := signedPhase l
  have hb := referenceP_scaled_bound
    (P.lam_pos l.1)
    (P.u_pos l.1)
    (P.L_pos l.1) zero_lt_one $ by simpa [length_sign, P] using hv
  simp [length_sign, P] at hb
  exact hb.trans $ exp_le_exp_of_le $ by
    nlinarith [mul_le_mul_of_nonneg_right (show gaussianRate B N0 ≤
      ActualGaussianCoverage.gaussianRate (P.lam l.1)
        (P.u l.1) from gaussianRate_mono
    (choice B N0).prepared.u_pos $ prepared_lambda_lower _ slots.radius_pos l.2 l.1)
      $ mul_nonneg (sq_nonneg $ v / (phases B N0 0).L l.1 - 1 / 2) ((phases B N0 0).L_pos l.1).le]
theorem periodizedGaussian_all_gains a β :
    UniformClass strip (fun _ _ x ↦ sqrt $ strip.zeta x) β
      $ periodized a $ nativeGaussian (B := B) (N0 := N0) :=
  copy_sum copyCells (copied_support a fun l _ ↦ nativeGaussian_core l)
    (indexed_gaussian_weighted_all_gains
      (copied_uniformLocalJets $ show (signDomain $ radialDomain _).Jets _ $ nativeGaussian from
        complex_velocity_native_jets.polynomial_smul $ gaussian_polynomial.directional _)
      (h := h) rfl _ _ gaussianLengthLower gaussianLengthLower_pos
      (fun _ i _ hi ↦ gaussianLength_near _ _ hi.2) (gaussianRate_pos B N0)
      (fun n i x _ hi ↦ envelope_copy _ n hi.2 hi.1 ▸ nativeEnvelope_gaussian _ hi.1.2)
      (fun n i x _ _ hm ↦ by
        -- on the plateau of the profile the Gaussian factor is locally constant
        filter_upwards [(show rDeriv (gaussian i.1.1) =ᶠ[𝓝 _] rDeriv (fun _ ↦ 1) from
          ((profile_eventually_one hm).comp_tendsto (continuousAt_snd.snd.div_const _).tendsto).fderiv).comp_tendsto
            (chartCopyPoint_smooth ..).continuous.continuousAt.tendsto] with y hy
        simp_all [copied, nativeGaussian]) β)
    (fun _ _ _ _ ↦ sqrt_nonneg _) fun _ _ _ _ _ ↦ copyPatch_or_zero _ _ _ _ _ _
def labelCarrier : Set MeanPoint :=
  {x | ∃ k,
    (nativeSlow l.1 $ toAbsolute n x,
      (geometry l.2 l.1).coordinates k (toAbsolute n x).2) ∈
      actualSourceCore slots.radius l.1}
theorem labelCarrier_closed : IsClosed $ labelCarrier l n := by
  convert (sourceRegion_closed (S := actualSlowCore l.1) (isClosed_tsupport _) (geometry l.2 l.1) slots.radius
    (slotLength slots.radius h $ cellBand l.1) 1).preimage ((coefficientPoint l.1 n).comp zeroSection).continuous
  · rfl -- the product and the normed topology on `MeanPoint` agree
  ext x
  simp [labelCarrier, sourceRegion, actualSourceCore, nativeUnion, nativeCell, coefficientPoint]
def chartGaussian :
    ℕ → WavePoint → ComplexVector :=
  excludedSlotError (PrimaryResidualClass.directions $ commonContext B)
    (chartCutoff l.2 l.1) (signedCoefficients l).amplitude 0
theorem chartCutoff_germ k {x}
    (hc : (copyPoint l.2 l.1 n k x).2 ∈ (clockWindow l.1).core) :
    chartCutoff l.2 l.1 n =ᶠ[𝓝 x]
      fun y ↦ gaussian l.1 $ copyPoint l.2 l.1 n k y :=
  ((coefficientPoint l.1 n).continuous.continuousAt.eventually $ periodicClock_germ _ _ (clockWindow_injective ..) k hc).mono
    fun _ ↦ congrArg (profile $ · / _)

theorem pressureAlias_flat B {u : State MeanPoint} {γ}
    (H : MeanStateRegularity.PrimitiveData ActualPrimary.standardRegion (leftRadius ActualPrimary.nominal) (rightRadius ActualPrimary.nominal)
      (commonContext B) u)
    (ho : OperatorBounds strip (commonContext B).operators kappa)
    (hb : BaseBounds strip (commonContext B).base)
    (hu : CumulativeBounds strip u)
    (hW : ∀ i j, MeanClass strip γ $ u.covariance i j) β :
    MeanClass strip β (fun n z ↦ pressureAliasState commonGauge (commonContext B) u n (z, 0)) :=
  have hreg := H.source $ leftRadius_pos nominal
  have := pressureSource_shell _ (leftRadius_pos _) (radii_ordered _) hreg
  commonGauge_eq_similarity ▸ (meanClass_compactAlias_superflat (radii_ordered _) outgoing.h_pos one_ne_zero (native_le_index_add h outgoing.h_nonneg) bandGrowth_ge_one (le_max_right _ $ S ·)
    this.1 this.2
    (meanClass_pressureSource _ _ hreg $
      have hr := hu.velocity.radial.mono_exponent (show 9 / 10 + 1 ≤ _ by norm_num)
      have cov i j := (hW i j).mono_exponent $ min_le_right (9 / 10) γ
      ho.radialForce_mem (hr.mono_exponent (by norm_num))
        (((diagDelta_mem ho hb.radial hr $ by norm_num).mono_exponent (by norm_num)).add $ cov 0 0)
        (((crossDelta_mem ho hb.radial hb.axial hr hu.velocity.axial $ by norm_num).mono_exponent (by norm_num)).add $ cov 2 0)
        ((StripData.Jets.mono_exponent (by simpa [radialAngular] using diagDelta_mem ho hb.angular (by simpa using hu.velocity.angular) $ by norm_num) $ min_le_left _ _).add $ cov 1 1)) β).neg.clm (ContinuousLinearMap.single ℝ (fun _ : Fin 3 ↦ ℝ) 0)

theorem temporalAlias_flat B {u : State MeanPoint} {α}
    (H : MeanStateRegularity.PrimitiveData ActualPrimary.standardRegion (leftRadius ActualPrimary.nominal) (rightRadius ActualPrimary.nominal)
      (commonContext B) u)
    (hp : (reconstructState commonGauge (commonContext B) u).pressure = u.pressure)
    (hu : MeanClass strip α $ u.axialResidual $ commonContext B) β :
    MeanClass strip β (fun n z ↦ temporalAliasState commonGauge h (index h) (commonContext B) u n (z, 0)) := by
  have he := temporalAliasState_mean_bounds _
    _ _
    _ zero_lt_one outgoing.h_pos one_ne_zero
    _ _ (native_le_index_add h outgoing.h_nonneg)
    (fun n ↦ (index_le_native h n).trans le_self_add)
    bandGrowth bandGrowth_ge_one (fun _ ↦ le_sup_right) _ u H
    (commonGauge_eq_similarity ▸ hp) rfl rfl hu β
  rwa [actualGauge, ← commonGauge_eq_similarity] at he

theorem initialAlias_all_gains B N0 β :
    MeanClass strip β $ CorrectionStep.aliasSlice (initialized B N0) := by
  rw [initialized_aliasSlice]
  have hb := initial_cumulative_bounds B N0
  exact (temporalAlias_flat B (primary_primitive B N0) rfl
    (reconstructed_bounds B N0).2.2.2.1 β).add $
    pressureAlias_flat B
      (ranked_primitive_of_seed B N0 $ seed_primitive B N0)
      (startup_operator_bounds B)
      (context_base_bounds certificate modulation _ B standardRegion _)
      ⟨hb.velocity, hb.pressure⟩
      (fun i j ↦ by
        simp [ranked, temporal, rankStageState, temporalStageState, State.addIncrement]
        exact (covariance_bounds B N0).1 i j) β
end ActualInitialExcluded

-- === NavierStokes.ActualCarrierGeometry ===
namespace ActualCarrierGeometry
open ActualPrimary ActualInitialExcluded ActualPrimaryBounds ActualPrimaryCovariance BaseChartJets ChartScales CommonCoverSolve CoordinateAlgebra NominalConeAssembly PositiveRepresentatives PrimaryGeometryAssembly Real SlotColoring SquaredPartition
open SimilarityHomogeneity (chartQ)
variable {B N0} (l : SignedLabel B N0)
def geometricThreshold :=
  (exists_positive_reference_charts
    outgoing.h_pos outgoing.h_lt_half
    (activeLeft_pos nominal)
    (active_order (W := nominal)).le).choose
def startingThreshold requested := max requested geometricThreshold
theorem cell_q_range (hN : geometricThreshold ≤ N0) L {p}
    (hp : p ∈ (preparedDomain B N0).carrier L) :
    chartQ h p ∈ Ioo (1 / 4 : ℝ) 4 :=
  ((exists_positive_reference_charts outgoing.h_pos outgoing.h_lt_half
    (activeLeft_pos nominal) active_order.le).choose_spec
      L.val (hN.trans $ (threshold B N0).trans L.property) p $ carrier_in_baseDomain L hp).2.2.2.2.1
theorem sourceCell_subset_clock {L : Label B N0} :
    sourceCell slots.radius
        (slotLength slots.radius h $ cellBand L) 1 ⊆
      (clockWindow L).core := fun z hz ↦
  have ht := sourceCell_time ((phases B N0 0).L_pos L) (by norm_num) hz
  ⟨hz.1, ht.1.le, ht.2.le.trans_eq (div_one _)⟩
theorem labelCarrier_slow_core (l : SignedLabel B N0) n {x : MeanPoint} (hx : x ∈ labelCarrier l n) :
    nativePoint n x l.1 ∈ actualSlowCore l.1 :=
  hx.choose_spec.1
theorem logCoordinate_in_broad_band {q} (hq : 0 < q) {n}
    (hlo : Q n / 4 < q) (hhi : q < 4 * Q n) :
    logCoordinate q ∈ Ioo ((n : ℝ) - 2) ((n : ℝ) + 2) := by
  have hQ := Q_pos n
  have h2 := log_pos one_lt_two
  have h4 : log 4 = 2 * log 2 := by rw [← log_rpow two_pos]; norm_num
  have hlogQ : log (Q n) = -n * log 2 := log_rpow two_pos _
  rw [mem_Ioo, logCoordinate, lt_div_iff₀ h2, div_lt_iff₀ h2]
  constructor
  all_goals linarith [log_lt_log (div_pos hQ four_pos) hlo, log_lt_log hq hhi, log_div hQ.ne' four_ne_zero, log_mul four_ne_zero hQ.ne']
theorem labelCarrier_log_band {x} (hN : geometricThreshold ≤ N0) {l : SignedLabel B N0} {n} (hT : 0 < x.1.2.1) (hx : x ∈ labelCarrier l n) :
    logCoordinate (physicalScale n x) ∈
      Ioo ((cellBand l.1 : ℝ) - 2)
        ((cellBand l.1 : ℝ) + 2) := by
  rcases cell_q_range hN _ $ native_support_in_carrier _ ⟨labelCarrier_slow_core l n hx, nativePoint_time n hT _⟩ with ⟨h1, h2⟩
  rw [← nativePoint_scale n hT]
  unfold similarityScale chartQ at *
  apply logCoordinate_in_broad_band
  all_goals nlinarith [Q_pos $ cellBand l.1]
theorem labelCarrier_near (hN : geometricThreshold ≤ N0) {l : SignedLabel B N0} {n x}
    (hT : 0 < x.slowPair.1) (hq : SimilarityCoordinates.coordinateQ (2 * h) x.slowPair ∈ Ioo (1 / 2 : ℝ) 2)
    (hc : x ∈ labelCarrier l n) : near l n := by
  have := Q_pos n
  have := PhysicalWaveSum.logCoordinate_in_band (n := n) (mul_pos this $ hq.1.trans' one_half_pos)
      (by nlinarith [hq.1])
      $ by nlinarith [hq.2]
  have := labelCarrier_log_band hN hT hc
  have : (n : ℝ) < cellBand l.1 + 3 ∧ (cellBand l.1 : ℝ) < n + 3 := by grind [physicalScale]
  norm_cast at this
  have : 4 ≤ cellBand _ := label_large l
  constructor
  omega
  simp [levels]
  omega
theorem labelCarrier_phaseCell (hN : geometricThreshold ≤ N0) l n {x}
    (hx : x ∈ fullStrip.domain)
    (hc : x.1 ∈ labelCarrier l n) :
    ∃ k,
      near l n ∧
      (fullCopy l n k x).1 ∈
        (preparedDomain B N0).carrier l.1 ∧
      (fullCopy l n k x).2 ∈ (clockWindow l.1).core :=
  hc.elim fun k hk ↦ ⟨k, labelCarrier_near hN (nativeStrip_time hx) hx.1.2 hc, native_support_in_carrier _ ⟨hk.1, nativePoint_time n (nativeStrip_time hx) _⟩, sourceCell_subset_clock hk.2⟩
theorem nativeSlowCore_physicalBox
    {p} (hp : p ∈ actualSlowCore l.1) :
    position l.1 p ∈ physicalBox (D h) (signedLabelOf l) := by
  intro j
  let n := cellBand l.1
  have hq := rpow_pos_of_pos (Q_pos n) $ axisExponent (D h) j
  have hb := nativeMask_tsupport_subset (n := n) l.1.val.property.1 _ hp j
  change |slowCoord (scaleSlow _ _ p) j - width _ j n * ↑((label l.1).2 j)| ≤ 2 * width (D h) j n
  rw [slowCoord_scale, width_eq_scale, mul_assoc, ← mul_sub, abs_mul, abs_of_pos hq]
  nlinarith [(abs_nonneg _).trans hb]
theorem labelCarrier_window (hN : geometricThreshold ≤ N0)
    (l : SignedLabel B N0) n {x}
    (hx : x ∈ standardStrip.domain)
    (hc : x ∈ labelCarrier l n) :
    physicalWindow n x ∈
      LabelSumBounds.closedWindow (D h)
        (signedLabelOf l) :=
  ⟨(labelCarrier_log_band hN (nativeStrip_time hx) hc).imp le_of_lt le_of_lt, show physicalPosition n x ∈ _ from
    nativePoint_position n x l.1 ▸ nativeSlowCore_physicalBox l (labelCarrier_slow_core l n hc)⟩
theorem geometry_liftedSupport {g : Geometry}
    {C S}
    (hCS : (g.center + g.basis ·) '' C ⊆ S)
    {k Y}
    (hY : g.coordinates k Y ∈ C) : Y ∈ SlotGeometry.liftedSupport g.gap S :=
  ⟨_, hCS ⟨_, hY, rfl⟩, by simp [SlotGeometry.torusEq, Geometry.coordinates, ← coverPower_iterate, SlotGeometry.lattice, TorusAverages.latticePoint, sub_add_eq_sub_sub]⟩
end ActualCarrierGeometry

-- === NavierStokes.ActualInitialization ===
namespace ActualInitialization
open LabelSupportPreservation CorrectionStep ActualPrimary ActualPrimaryBounds ActualInitialCoherence HarmonicMeanInteraction HarmonicWaveInteraction UniformHarmonicInteraction ChartScales LocalizedWaveBounds ActualInitialMean UniformBlockBounds SignedWaveUpdate PrimaryResidualClass HarmonicCalculus GaussianTailFlat ActualInitialExcluded ActualPrimaryDynamics CoordinateAlgebra HarmonicFields CopyAngularInvariance ParticularWaveAssembly ActualBaseResidual ActualInitialMeanEquation LabelData LabelSumBounds
abbrev Index B N0 := Label B N0 × Fin 2
variable {B N0}
export ActualPrimaryCoherence.InitialBlocks
  (phase angularMode primaryBlock tangentBlock gaussianBlock angularMode_ne_zero
    phase_split primaryBlock_represents tangentBlock_represents gaussianBlock_represents)
section
variable (n) (l : Index B N0)
def meanControlCell : Set MeanPoint :=
  {x | ∃ k, (x,0) ∈ controlCell n (l, k)}
end
variable (l : Index B N0) (n)
theorem primaryBlock_band : (primaryBlock l).BandLimited 1 :=
  coefficientBlock_band ..
theorem primaryBlock_zeroMode : ZeroMode $ primaryBlock l :=
  (coefficientBlock_zero_coefficient ..).1
abbrev strip := standardStrip
abbrev envelope := ActualPrimaryBounds.envelope l
theorem envelope_nonneg n x :
    0 ≤ envelope l n x := ActualPrimaryBounds.envelope_nonneg ..
theorem envelope_le_one n x :
    envelope l n x ≤ 1 := fullEnvelope_le_one l n (x, 0)
theorem strip_time x (hx : x ∈ strip.domain) : 0 < x.1.2.1 :=
  nativeStrip_time hx
def goodBlock :=
  coefficientBlock (signedCoefficients l).frequency
    (phase l) (angularMode l) (fun n x ↦ chartGood standardRegion l.2 l.1 n (x,0)) 0
theorem goodBlock_represents :
    (goodBlock l).oscillation = chartGoodField standardRegion l.2 l.1 := by
  funext n ⟨x, θ⟩ i
  unfold goodBlock chartGoodField chartGood HarmonicBlock.oscillation coefficientBlock vectorMode mode
  simp [field_conjugatePair, ← phase_split l n, character_eq_carrier, invariant_eq_zeroSlice (((chartCoefficients_angular l.2 l.1 n).constructedGood $ primaryChartStrip standardRegion).component i)]
def patch : SignedStressPrimitive.Patch where
  a := PrimaryTargetBounds.leftRadius nominal
  b := PrimaryTargetBounds.rightRadius nominal
  left := rankInner
  right := rankOuter
  a_pos := PrimaryTargetBounds.leftRadius_pos nominal
  a_lt_left := active_left_before_rank
  left_lt_right := rank_radii_ordered
  right_lt_b := rank_before_active_right
def geometry : SignedMeanGain.Geometry where
  coord := 2 * h
  region := standardRegion
  patch := patch
  leftWeight := FinalSlowBase.edgeExponent nominal / 4
  rightWeight := 1
  left_pos := div_pos (FinalSlowBase.edgeExponent_pos nominal) $ by norm_num
  right_pos := zero_lt_one
  epsilon := epsilon h
  slow := bandGrowth
  scaleBounds := bandJetScales outgoing.h_nonneg
  gauge := commonGauge
  inner_eq := rfl
  outer_eq := rfl
  exponent_pos := radialExponent_pos outgoing.h_nonneg
  length_eq := fun _ ↦ rfl
  fast := CommonBaseContext.fastCoefficient h $ CommonWindow.index h
  axial := (0, 1)
  time := (1, 0)
  temporal := TorusInverse.vector .temporal
theorem phase_smooth_full :
    SmOn ((signedCoefficients l).phase n) $ liftDomain strip.domain :=
  (chart_phase_smooth _ _ n).mono $ piece_domain_positive standardRegion
theorem phase_smooth :
    SmOn (phase l n) strip.domain :=
  smooth_zeroSection $ phase_smooth_full l n
theorem primaryBlock_velocity_smooth i :
    SmoothCoefficients strip.domain $ (primaryBlock l).velocity n i :=
  smooth_conjugatePair (smooth_zeroSection $ (contDiffOn_pi.mp (piece_exactAmplitude_smooth standardRegion _ _ n) i).mono (strip_time ·.1 ·)) _
theorem primary_modeSolenoidal :
    ModeSolenoidal strip (commonContext B) $ primaryBlock l := by
  apply modeSolenoidal_of_full _ _ (phase_smooth l) (angularMode_ne_zero l) $ primaryBlock_velocity_smooth l
  intro n x hx
  have hx := piece_domain_positive standardRegion hx
  have h := positiveRadialChart_open.mem_nhds hx
  erw [(primaryBlock_represents l).1, ← directions_radial, ← directions_axial (s := strip) rfl, divergence_map realProjection _ _ _ _ fun i ↦ ((contDiffOn_mode _ (chart_phase_smooth _ _ n) $ contDiffOn_pi.mp ((piece_exactAmplitude_smooth standardRegion _ _ n).mono fun _ ↦ And.right) i).contDiffAt h).diffAt,
    realizedCoefficient_divergence_at (chartCoefficients_frequency_pos _ _ n).ne' (piece_geometry standardRegion B n x hx) ((chart_phase_smooth _ _ n).contDiffAt h)
        (((chart_cutoff_smooth _ _ n).contDiffOn.smul $
          (chart_amplitude_smooth _ _ n).mono fun _ ↦ And.right).contDiffAt h) (piece_normal_ne standardRegion _ _ n hx) $ eventually_of_mem h fun _ hy ↦ piece_tangent standardRegion _ _ n hy.2, map_zero]
theorem phase_angular_affine :
    AffinePhase ((0 : MeanPoint),1)
      ((angularMode l n : ℝ) / (signedCoefficients l).frequency n)
      $ (signedCoefficients l).phase n := by
  intro x t
  simp [angularMode, chartCoefficients, absolutePhase]
  ring
export ActualInitialExcluded (labelCarrier labelCarrier_closed)
theorem native_source_core {x} (hg : gaussian l.1 x ≠ 0) (hr : rawVelocity l.2 l.1 x ≠ 0) :
    x ∈ actualSourceCore slots.radius l.1 := by
  let e0 := (phases B N0 0).L l.1
  have hga : |x.2.2 / e0 - 1 / 2| < 1 / 3 :=
    lt_of_not_ge (hg $ profile_zero ·)
  have hL := (phases B N0 0).L_pos l.1
  refine ⟨spatialMask_native_support _ _ fun hz ↦ hr $ by simp_all [rawVelocity, PartitionedCovariance.amplitude],
    Ioo_subset_Icc_self $ rawVelocity_transverse _ _ x hr, ?_⟩
  change e0 / 1 / 6 ≤ x.2.2 ∧ x.2.2 ≤ 5 * (e0 / 1) / 6
  constructor <;> nlinarith [abs_lt.mp hga, div_mul_cancel₀ x.2.2 hL.ne']
variable (B N0) (i)
abbrev _root_.NavierStokes.ActualCycleState B N0 :=
  CycleState (activeLabels standardRegion B N0) $ tangentBlock (B := B) (N0 := N0)

def initialCycleState : ActualCycleState B N0 where
  state := initialized B N0
  velocity l := (primaryBlock l).velocity
  pressure l := (primaryBlock l).pressure
  gaussian l := (gaussianBlock l).velocity
  residualBand := 2

theorem initialCycleState_blocks (l : Index B N0) :
    (initialCycleState B N0).blocks l = primaryBlock l := by aesop

theorem operators :
    OperatorBounds strip (commonContext B).operators kappa :=
  CommonBaseContext.context_operator_bounds certificate modulation
    upper B standardRegion $ index_le_native h
theorem base_bounds :
    BaseBounds strip (commonContext B).base :=
  CommonBaseContext.context_base_bounds certificate modulation
    upper B standardRegion $ index h
theorem radialDirection_smooth :
    SmOn (radialDirection (commonContext B) n)
      $ liftDomain strip.domain := liftDirection_smooth $ (slowGeometry (operators B)).radial_class.smooth n
theorem axialDirection_smooth :
    SmOn (axialDirection (commonContext B) n)
      $ liftDomain strip.domain :=
  contDiffOn_const.prodMk contDiffOn_const
theorem fullNormal_slice_local :
    LocalUnweighted strip meanControlCell 0
      (fun n (l : Index B N0) x ↦ (signedCoefficients l).normal (primaryChartStrip standardRegion) (directions $ commonContext B) n (x, 0) i) :=
  ((chart_normal_local.clm $ EuclideanSpace.proj i).precomp_linear zeroSection).of_copy_germs
    (by simp) fun _ _ hx ↦
      .inl $ hx.2.imp fun _ hk ↦ ⟨⟨hx.1, hk⟩, .rfl⟩
theorem slowNormal_local :
    LocalUnweighted strip meanControlCell 0
      (fun n (l : Index B N0) x ↦ slowNormal
        (operators B) (phase l) n x i) := by
  by_cases hi : i = 1 <;> [refine (WeightedJets.zero (by simp)).congr_on ?_ ?_; refine (fullNormal_slice_local B N0 i).congr_on ?_ ?_]
  all_goals first | exact fun _ ↦ strip.isOpen_domain | rintro ⟨n, l⟩ _ hy
  all_goals
    fin_cases i
    all_goals simp_all [slowNormal, slowGeometry, phaseNormal, along, WaveCoefficients.normal, directions_radial]
    all_goals try rw [directions_axial rfl]
  all_goals exact DFunLike.congr_fun (((phase_smooth_full l n).contDiffAt_open (liftDomain_open strip.isOpen_domain) hy).diffAt.hasFDerivAt.comp _ zeroSection.hasFDerivAt).fderiv.symm _
theorem frequency_local :
    LocalUnweighted strip meanControlCell (-(1/2 : ℝ))
      $ fun n (l : Index B N0) (_ : MeanPoint) ↦ (primaryBlock l).frequency n :=
  carrier_band.jets (s := strip) _ _
theorem angularFrequency_local :
    LocalUnweighted strip meanControlCell (-(1/2 : ℝ))
      $ fun n (l : Index B N0) (_ : MeanPoint) ↦ ((primaryBlock l).angularFrequency n : ℝ) := by
  have hm' := ((frequency_local B N0).coefficient_smul $
    (show UnweightedClass strip 0 _ from radius_unweighted.precomp_linear zeroSection).restrict_patch Prod.fst).coefficient_smul $
      fullNormal_slice_local B N0 1
  simp only [add_zero] at hm'
  exact hm'.congr_on (fun _ ↦ strip.isOpen_domain)
    fun (n, l) _ hy ↦ by
      simp [WaveCoefficients.normal, phaseNormal, along, PrimaryResidualClass.directions,
        (phase_angular_affine l n).directional_eq
          ((phase_smooth_full l n).contDiffAt_open (liftDomain_open strip.isOpen_domain) (x := (_, 0)) hy).diffAt]
      field_simp [(chartCoefficients_frequency_pos ..).ne']
      rw [mul_right_comm]
      exact mul_div_cancel_right₀ _ (nativeStrip_radius hy).ne'
theorem initial_invariant_on {S : Index B N0 → ℕ → Set MeanPoint}
    (hs : ∀ l, HarmonicSourceSupport.InputSupportOn geometry.domain (S l)
      (primaryBlock l) (gaussianBlock l).velocity 0) :
    CycleAnalyticInvariant geometry (commonContext B)
      (tangentBlock (B := B) (N0 := N0)) envelope S (1/5) (initialCycleState B N0) where
  representation := by
    constructor
    iterate 2 simp [↓initialCycleState_blocks, initialCycleState, initialized_fields, seed, fieldSum, primaryBlock_represents]
    · exact fun n x i ↦ (congr_fun₃ (initialized_fields B N0).2.2.2.1 n x i).trans $ Finset.sum_congr rfl fun l _ ↦ congr_fun₃ (gaussianBlock_represents l).symm n x i
    simp [ofBlock, aliasField, vectorField]
    intros
    rfl
  bands := ⟨fun l ↦ by grind [initialCycleState_blocks, initialCycleState, primaryBlock_band], fun _ _ _ ↦ (band_conjugatePair 1 _).mono one_le_two⟩
  realVelocity _ := coefficientBlock_symmetric
  inputSupport := hs
  zeroVelocity := primaryBlock_zeroMode
  zeroPressure _ := (coefficientBlock_zero_coefficient ..).2
  zeroGaussian _ _ _ := by
    ext
    erw [pair_apply]
    norm_num
  coefficientSmooth l n i := smooth_conjugatePair (smooth_zeroSection $ (contDiffOn_pi.mp (piece_exactAmplitude_smooth standardRegion _ _ n) i).mono fun _ ↦ geometry.region.time_pos _) _
  pressureCoefficientSmooth l n := smooth_conjugatePair (smooth_zeroSection $ (chart_cutPressure_smooth _ _ n).mono fun _ ↦ geometry.region.time_pos _) _
  gaussianCoefficientSmooth l n i := smooth_conjugatePair (smooth_zeroSection $ (contDiffOn_pi.mp ((((absoluteGaussianCoefficient_smooth _ _).comp
    (absoluteChart n).contDiff.contDiffOn $ absoluteChart_positive n).const_smul _).congr
    fun x _ ↦ gaussianCoefficient_representation ..) i).mono fun _ ↦ geometry.region.time_pos _) 1
  solenoidal := primary_modeSolenoidal
  wave := exact_block_uniform.1
  pressure := tangent_block_uniform.2
  difference i j := (((chart_difference_uniform.clm $ .proj i).precomp_linear zeroSection).conjugatePair 1 j |>.mono_loss (fun _ ↦ strip.epsilon_le_one _)
      fun _ ↦ by norm_num [kappa]).congr_values fun _ _ ↦ pair_sub_apply ..
  cumulative := initial_cumulative_bounds B N0
  covariance i j := by
    unfold State.covariance
    exact initialized_fields B N0 |>.1 ▸ (ActualInitialMean.covariance_bounds B N0).1 i j
  residual :=
    have hprimary : UniformVelocity strip envelope (1/2) fun l : Index B N0 ↦ primaryBlock l :=
      fun i j _ ↦ exact_block_uniform.1 i j
    meanStage_residual_uniform _ _ (by norm_num [kappa]) (seed B N0) _ _
      (by simp [seed, updated, initialCycleState]) (base_bounds B).smooth
      (by constructor; all_goals exact fun _ ↦ contDiffOn_const)
      (meanIncrement_of_cumulative (initial_cumulative_bounds B N0).velocity) primaryBlock hprimary
      (slowNormal_local B N0) (frequency_local B N0) (angularFrequency_local B N0)
      (fun n l x hx hc i j _ ↦ by
        filter_upwards [((actual_input_cover l n hx).resolve_left hc).elim (wave_outputs_zero_germs fullStrip _) |>.2.1.comp_tendsto (Continuous.prodMk_left 0).continuousAt] with y hy
        simp_all [primaryBlock, blockOfCoefficients, coefficientBlock, conjugatePair_apply]
        erw [hy]
        simp) (gaussianBlock · |>.velocity) 0 0
      (fun _ _ _ ↦ by simpa using band_zero 0)
      (fun i j hj ↦ ((linearGoodBlock_cancel_uniform
        _ primaryBlock primaryBlock (fun l ↦ { primaryBlock l with velocity := 0 }) goodBlock
        (gaussianBlock · |>.velocity)
        (slowGeometry (operators B)).radial_class.smooth
        (fun _ ↦ contDiffOn_const) (base_bounds B).smooth
        primaryBlock_velocity_smooth
        (fun l n ↦ smooth_conjugatePair (smooth_zeroSection $ (chart_cut_pressure_uniform.each l).smooth n) 1)
        phase_smooth angularMode_ne_zero
        (by simp [ConjugateSymmetric]) (fun _ ↦ coefficientBlock_symmetric)
        (fun i j _ ↦ ((chart_good_uniform.clm $ .proj i).precomp_linear zeroSection).conjugatePair 1 j |>.mono_loss
          (fun _ ↦ strip.epsilon_le_one _)
          fun _ ↦ by norm_num [kappa])
        (fun l n x hx θ i ↦ (add_zero _).trans $ (show linearBlockField (commonContext B) (primaryBlock l) (primaryBlock l) n (x, θ) i = chartLinearResidual standardRegion l.2 l.1 n (x, θ) i by
          have hU' := liftDomain_open strip.isOpen_domain
          open LinearWaveResidual Complex LiftedMeanResidual in
          simp [linearBlockField, chartLinearResidual, harmonicResidual_eq_context (c := commonContext B) (s := nativeStrip nominal standardRegion) (chartExact standardRegion l.2 l.1) n rfl rfl (by funext x i; fin_cases i; all_goals rfl), withCarrier_of_same ⟨rfl, rfl, rfl⟩, primaryBlock_represents, complexBase_eq]
          exact congrFun (realMap_linearResidual reCLM _ _ _ hU' (radialDirection_smooth B n) contDiffOn_const (axialDirection_smooth B n) (fun i ↦ contDiffOn_mode _ (phase_smooth_full l n) $ (contDiffOn_pi.mp (piece_exactAmplitude_smooth standardRegion _ _ n) i).mono (strip_time ·.1 ·))
            ((contDiffOn_mode _ (phase_smooth_full l n) ((chart_cut_pressure_uniform.each l).smooth n)).contDiffAt_open hU' hx).diffAt hx).symm i).trans $
            (linearResidual_eq (x := (x, θ)) _ _ _ _ ⟨nativeStrip_radius hx, nativeStrip_time hx⟩ i).trans $
              goodBlock_represents l ▸ gaussianBlock_represents l ▸ rfl) i j hj).add $ uniform_realCoefficients _ (fun m ↦ (transport_uniform _ (operators B) hprimary hprimary
        primaryBlock_zeroMode primaryBlock_zeroMode primaryBlock_band phase_smooth
        primary_modeSolenoidal (fun l n x _ ↦ envelope_nonneg ..) (fun l n x _ ↦ envelope_le_one ..) m i).mono_exponent $ by norm_num [kappa]) j).congr fun l n x hx ↦ by
          simp [linearGoodBlock, residualBlock, ofBlock, waveResidualCoefficients, residualCoefficients, nonconstant_apply_of_ne _ hj, show stateMean (seed B N0) n = 0 by ext y k; fin_cases k; all_goals rfl, nonlinearResidual]
          ring!) $ by norm_num
  mean := (initial_bounds B N0).2.1
  baseErrorContinuous n x hx := (initialized_fields B N0).2.2.1 ▸ baseError_angular_continuous certificate
      modulation upper B n (strip_time x hx)
  meanSolenoidal := initialized_meanSolenoidal B N0
  debt := (initial_bounds B N0).2.2.1
  primitives := initialized_primitive B N0
  pressure_reconstructed := rfl
  masses := (initial_bounds B N0).2.2.2.1
  gaussianFlat beta i j := (((periodizedGaussian_all_gains _ beta).congr fun l n x hx ↦ show _ = chartGaussian l n (x, 0) by
      by_cases hn : near l n
      · rcases copySum_cover (copied_support (2 * A h + 1 / 2) (fun l _ ↦ nativeGaussian_core l) l n) x with ⟨k, hk, he⟩ | ⟨hc, he⟩
        · have hc : (copyPoint l.2 l.1 n k (x, 0)).2 ∈ (clockWindow l.1).core := by aesop
          have e2 := copyPoint_hasFDerivAt l.2 l.1 n k (x, 0)
          refine he.eq_of_nhds.trans $ (ite_eq_left hn).trans ?_
          simp [chartGaussian, excludedSlotError, GraphDirections.Dfast, along, (chartCutoff_germ l n k hc).fderiv.self_of_nhds, (amplitude_germ _ _ _ _ hc).self_of_nhds, nativeGaussian, copyAmplitude, smul_smul]
          rw [fderiv_fun_comp (g := gaussian l.1) _ ((profile_contDiff.comp $ contDiff_snd.snd.div_const _).differentiable (by simp) _) e2.differentiableAt, ContinuousLinearMap.comp_apply, e2.fderiv, copyLinear_fast, show (0, (0, clockScale l.1 n)) = clockScale l.1 n • ((0, (0, 1)) : MeanPoint) by simp, map_smul, smul_eq_mul, mul_right_comm]
          congr 2
          erw [PhysicalParticularWave.ratioPower_mul (Q_pos n) (Q_pos _)]
          unfold coefficientScale A
          ring_nf
        · exact he.eq_of_nhds.trans (by simp [chartGaussian, excludedSlotError,
            (coefficient_zero_germs _ _ n (x := (x, 0)) hc).1.eq_of_nhds])
      · simp [periodized, copySum, copied, hn, chartGaussian, excludedSlotError,
          ← periodized_velocity_eq l n hx]).clm (.proj i)).conjugatePair 1 j
  axisFlat := initialAlias_all_gains B N0
end ActualInitialization

-- === NavierStokes.ActualCarrierTransportBase ===
namespace ActualCarrierTransportBase
open CorrectionInitialization.ActualPrimary BaseChartJets ChartScales CommonCoverTransport
abbrev Index B N0 := Label B N0 × Fin 2
variable {B N0 : ℕ} (l : Index B N0)
export ActualInitialExcluded (labelCarrier)
def parameterDomain : Set SlowPoint :=
  {p | p.2 ∈ standardRegion.carrier}
section
variable (n : ℕ)
def Ordered :=
  index h n ≤ nativeIndex h (cellBand l.1)
def referenceLength :=
  (signedPhase l).L l.1
theorem referenceLength_pos : 0 < referenceLength l :=
  (signedPhase l).L_pos l.1
def clock :=
  PhysicalParticularWave.clockWeight h (Q n)
    $ Q $ cellBand l.1
theorem clock_pos : 0 < clock l n :=
  PhysicalParticularWave.ratioPower_pos (Q_pos n) (Q_pos _) _
def spatialLabel :=
  PartitionedCovariance.signedLabel (PrimaryGeometryAssembly.label l.1) l.2
def referenceGeometry :=
  ActualSignedGeometry.slotGeometry slots vectors_det (spatialLabel l) 0
def gap :=
  nativeIndex h (cellBand l.1) - index h n
def geometry :=
  transportGeometry (referenceGeometry l) (gap l n)
    (clock_pos l n).ne'
theorem reference_refine :
    refineGeometry (referenceGeometry l) (gap l n) =
      chartGeometry n l.2 l.1 := by
  simp [refineGeometry, referenceGeometry, ActualSignedGeometry.slotGeometry, CommonCoverClass.bandGeometry]
  rfl
end
section
variable (n)
theorem coordinates_clock k Y :
    nativeTimeMap (clock l n) ((geometry l n).coordinates k Y) =
      (chartGeometry n l.2 l.1).coordinates k Y := by
  erw [coordinates_transport, ← coordinates_refine, reference_refine]
def activeSlowCore := by
  classical
  exact if Ordered l n then nativeParameter l.1 n ⁻¹' actualSlowCore l.1 else ∅
end
def cutoff n :=
  nativeCutoff slots.radius (referenceLength l) slots.radius_pos (referenceLength_pos l) $ clock l n
theorem geometry_outer_injective n :
    InjOn TorusAverages.quotientPoint
      $ ((geometry l n).center + (geometry l n).basis ·) ''
        outerCell slots.radius (referenceLength l) (clock l n) :=
  ((slots.injective _).mono $ ActualSignedGeometry.clock_outer_in_slot slots vectors_det outgoing.h_nonneg
    (ActualPrimaryBounds.label_large l) 0).mono $ image_subset_iff.2 fun z hz ↦ mem_image_of_mem _ (by change _ ∧ _ at hz ⊢; simp_all [TorusAverages.transverseChart_apply, ActualSignedGeometry.clockWindow, referenceWindow, clock_pos, div_le_iff₀', le_div_iff₀']; exact hz)
end ActualCarrierTransportBase

-- === NavierStokes.ActualCoreSupport ===
namespace ActualCoreSupport
open ActualInitialization ActualPrimary ActualPrimaryDynamics ChartScales PrimaryTargetBounds WaveEdgeExtension SimilarityHomogeneity ActualInitialExcluded GraphDirections GaussianTailFlat Filter.Eventually HarmonicCalculus
variable (B N0)
abbrev Index := ActualInitialization.Index B N0
def radialRatio (x : MeanPoint) :=
  x.1.1 / qLength (2 * h) x.slowPair
variable {B N0} (l : Index B N0) (n)
def nativeQ (x : MeanPoint) :=
  chartQ h (nativeParameter l.1 n x.1)
def positiveCore : Set MeanPoint :=
  {x | 0 < x.1.2.1 ∧ x ∈ labelCarrier l n ∧
    radialRatio x ∈ Icc (leftRadius nominal)
      (rightRadius nominal) ∧
    nativeQ l n x ∈ Icc (1 / 2 : ℝ) 2}
def refinedCarrier :=
  closure $ positiveCore l n
theorem refinedCarrier_closed :
    IsClosed $ refinedCarrier l n := isClosed_closure
theorem refinedCarrier_subset_broad :
    refinedCarrier l n ⊆ labelCarrier l n :=
  closure_minimal (fun _ hx ↦ hx.2.1) $ labelCarrier_closed l n
theorem mem_refinedCarrier_iff {x : MeanPoint} (hT : 0 < x.slowPair.1) :
    x ∈ refinedCarrier l n ↔ x ∈ labelCarrier l n ∧
      radialRatio x ∈ Icc (leftRadius nominal)
        (rightRadius nominal) ∧
      nativeQ l n x ∈ Icc (1 / 2 : ℝ) 2 :=
  have hh := mul_pos two_pos outgoing.h_pos
  have hh1 := (lt_div_iff₀' two_pos).mp outgoing.h_lt_half
  ⟨fun hx ↦ ⟨refinedCarrier_subset_broad l n hx,
    isClosed_Icc.closure_subset $ (continuousAt_fst.fst.div (((qLength_contDiffOn hh hh1).contDiffAt
      $ (isOpen_lt continuous_const continuous_fst).mem_nhds hT).continuousAt.comp continuousAt_fst.snd)
      (qLength_pos hh hh1 hT).ne').continuousWithinAt.mem_closure hx fun _ hp ↦ hp.2.2.1,
    isClosed_Icc.closure_subset $ ((SimilarityCoordinates.coordinateQ_smooth hh hh1
      (ActualSignedGeometry.slowChange_time (h := h) (p := x.1) (Q_pos n)
        (Q_pos $ BaseChartJets.cellBand l.1) hT)).continuousAt.comp
      (f := fun y : MeanPoint ↦ (nativeParameter l.1 n y.1).2)
      ((nativeParameter l.1 n).continuous.comp continuous_fst).continuousAt.snd).continuousWithinAt.mem_closure hx
      fun _ hp ↦ hp.2.2.2⟩,
    fun hx ↦ subset_closure ⟨hT, hx⟩⟩
section
variable {x : WavePoint} (hT : 0 < x.1.slowPair.1)
include hT
/-- Both cut coefficients use the same active copy and geometric support. -/
theorem cut_mem_refined {E V : Type} [AddCommMonoid E] [Module ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E} (g : MeanPoint → V)
    (hzero : (∀ k, (copyPoint l.2 l.1 n k x).2 ∉ (clockWindow l.1).core) → f = 0)
    (hcopy : ∀ k, (copyPoint l.2 l.1 n k x).2 ∈ (clockWindow l.1).core →
      nativeExtension nominal g (copyPoint l.2 l.1 n k x) = 0 → f = 0)
    (hattach : ∀ y, nativeExtension nominal g y ≠ 0 → rawVelocity l.2 l.1 y ≠ 0)
    (hf : chartCutoff l.2 l.1 n x • f ≠ 0) : x.1 ∈ refinedCarrier l n :=
  have hn := right_ne_zero_of_smul hf
  let ⟨k, hk⟩ := not_forall_not.mp $ hn ∘ hzero
  have ha := hn ∘ hcopy k hk
  have hr := of_not_not fun h ↦ ha $ nativeExtension_outside g h
  have hv := hattach _ ha
  subset_closure ⟨hT, ⟨k, native_source_core l ((chartCutoff_germ l n k hk).eq_of_nhds ▸ left_ne_zero_of_smul hf) hv⟩,
    Ioo_subset_Icc_self $ (show nativeRadius h (copyPoint _ _ n k x) = radialRatio x.1 from
        amplitudeRadius_chart _ n hT) ▸ hr,
    by
      rw [nativeQ, ← nativeSlow_toAbsolute_eq_slowChange l.1 n x.1]
      exact Ioo_subset_Icc_self $ spatialMask_q_range l.1 (copyPoint l.2 l.1 n k x).1 $
        by simp_all [rawVelocity, PartitionedCovariance.amplitude]⟩

theorem cut_amplitude_mem_refined
    (hx : x ∈ support (((signedCoefficients l).withCutoff
      $ chartCutoff l.2 l.1).amplitude n)) :
    x.1 ∈ refinedCarrier l n :=
  cut_mem_refined l n hT (outerRawVelocity l.2 l.1)
    (fun hz ↦ (coefficient_zero_germs l.2 l.1 n hz).1.eq_of_nhds)
    (fun k hk hz ↦ by simp [(amplitude_germ l.2 l.1 n k hk).eq_of_nhds, copyAmplitude, attachedRawVelocity, hz])
    (fun _ hx ↦ by simp_all [nativeExtension, extension, outerRawVelocity]) hx

theorem cut_pressure_mem_refined
    (hx : x ∈ support ((chartExact standardRegion l.2 l.1).pressure n)) :
    x.1 ∈ refinedCarrier l n :=
  cut_mem_refined l n hT (outerRawPressure l.2 l.1)
    (fun hz ↦ (coefficient_zero_germs l.2 l.1 n hz).2.eq_of_nhds)
    (fun k hk hz ↦ by simp [(pressure_germ l.2 l.1 n k hk).eq_of_nhds, copyPressure, attachedRawPressure, hz])
    (fun _ hx ↦ by simp_all [nativeExtension, extension, outerRawPressure, mt (rawPressure_zero_of_velocity_zero _ _ _)]) hx

end
theorem initial_inputSupport :
    HarmonicSourceSupport.InputSupportOn geometry.domain (refinedCarrier l)
      (primaryBlock l) (gaussianBlock l).velocity 0 := by
  apply HarmonicSourceSupport.InputSupportOn.of_fields _ _ _
    $ angularMode_ne_zero l
  all_goals
    intro n x hx hn θ
    have ht := geometry.region.time_pos _ hx
  · rw [(primaryBlock_represents l).1]
    exact congrFun ((notMem_tsupport_iff_eventuallyEq.mp
      (fun hz ↦ (notMem_tsupport_iff_eventuallyEq.mpr $ (by
        filter_upwards [continuousAt_fst.fst.snd.fst.eventually_const_lt ht, ((refinedCarrier_closed l n).preimage continuous_fst).isOpen_compl.mem_nhds hn] with y hyT hys
        by_contra hn
        exact hys $ cut_amplitude_mem_refined l n hyT hn)) $ (chartVelocity_tsupport standardRegion l.2 l.1 n) hz)).eq_of_nhds)
  · rw [(primaryBlock_represents l).2]
    change (mode _ _ ((chartExact standardRegion _ _).pressure n) _).re = 0
    simp [mode, show (chartExact standardRegion _ _).pressure n (x, θ) = 0 from
      of_not_not fun h ↦ hn $ cut_pressure_mem_refined l n ht h]
  · intro i
    change (gaussianBlock l).oscillation n _ i = 0
    rw [gaussianBlock_represents]
    change (chartGaussian l n _ i * _).re = 0
    rcases smul_eq_zero.1 (of_not_not fun h ↦ hn $ cut_amplitude_mem_refined l n (x := (x, θ)) ht h) with hz | hz
    · simp [chartGaussian, excludedSlotError, Dfast, along, (show IsLocalMin (chartCutoff l.2 l.1 n) (x, θ) from of_forall fun y ↦ hz ▸ (profile_mem_Icc _).1).fderiv_eq_zero]
    · simp [chartGaussian, excludedSlotError, hz]
  aesop
end ActualCoreSupport

namespace CorrectionStep.CycleAnalyticInvariant
open ActualInitialization ActualInitialMeanEquation CycleMeanEquation GaugeDebtIncrement
variable {B N0} {σ} {x : ActualCycleState B N0}
  {P : Index B N0 → ℕ → MeanPoint → ℝ} {S : Index B N0 → ℕ → Set MeanPoint}
  (H : CycleAnalyticInvariant geometry (ActualPrimary.commonContext B) tangentBlock P S σ x)
include H
theorem phase l n : SmOn ((x.blocks l).phase n) geometry.sdom :=
  phase_smooth l n
theorem angular l n : (x.blocks l).angularFrequency n ≠ 0 :=
  angularMode_ne_zero l n
/-- The mean and the carrier modes are solenoidal separately. Reassemble the
mean equation hypotheses only where the full residual is tested. -/
theorem meanHypotheses :
    LiftedMeanResidual.MeanHypotheses standardStrip.domain (ActualPrimary.commonContext B) x.state := by
  have hb := smoothTriple_mono H.primitives.base.smooth fun _ ↦ strip_to_positive
  have hm := smoothTriple_mono H.primitives.mean.regular.smooth fun _ hz ↦ (strip_to_positive hz).2
  have hv l n i j := (H.wave i j).smooth l n
  have he n : x.state.oscillation n = LabelSumBounds.fieldSum _ _ n :=
    funext₂ $ H.representation.velocity n
  have hw n i := he n ▸ fieldSum_smooth _ H.phase hv n i
  have hV n i := angularSum_data (V := standardStrip.domain) _ _ _ _ _ (H.angular · n) (H.representation.velocity n · i)
  have hP n := angularSum_data (V := standardStrip.domain) _ _ _ _ _ (H.angular · n) $ H.representation.pressure n
  exact ⟨standardStrip.isOpen_domain, by
      unfold Context.radius SmOn
      rw [H.primitives.operators.regular.radius_eq]
      fun_prop, fun z hz ↦ (strip_radius hz).ne', H.primitives.operators.regular.radialProfile.mono fun _ ↦ strip_to_positive, hb, hm,
    fun n ↦ ((H.primitives.pressure geometry.inner_pos geometry.exponent_pos geometry.length_eq
      H.pressure_reconstructed).smooth n).mono geometry.strip_subset, hw, fun n ↦ funext (H.representation.pressure n) ▸ ContDiffOn.sum fun l _ ↦ Complex.reCLM.contDiff.comp_contDiffOn $
        field_smoothOn (H.pressure · |>.smooth l n) (H.phase l n) _ _,
    fun n i ↦ (hV n i).1, fun n ↦ (hP n).1,
    fun n z _ i ↦ (hV n i).2 z |>.trans $ by simp [H.zeroVelocity _ n i],
    fun n z _ ↦ (hP n).2 z |>.trans $ by simp [H.zeroPressure],
    fun n _ ↦ base_divergence B n, fun n z hz ↦ (fullDivergence_parts _ _ standardStrip.isOpen_domain hb hm hw n hz).trans $ by
      simp [base_divergence B n hz, H.meanSolenoidal n _ hz, he n,
        fieldSum_divergence_zero _ H.phase hv H.zeroVelocity H.solenoidal n hz], H.baseErrorContinuous, fun n z hz i ↦ by
      have := H.baseErrorContinuous n z hz i
      have := H.representation.gaussian_angularContinuous n z i
      simp [ExcludedErrors.total, H.representation.alias_eq_lift]
      fun_prop⟩
end CorrectionStep.CycleAnalyticInvariant

end NavierStokes
end
