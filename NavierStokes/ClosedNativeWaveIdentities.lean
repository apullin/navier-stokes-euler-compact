import NavierStokes.ParticularControl

/-!
# Native wave identities

Harmonic-block bookkeeping, uniform wave-class interaction bounds, rank data, localized curl
realization, native principal equations, gauge mass preservation, wave and mean-stage
regularity, the correction step with its invariants, and the native-wave cancellation identities.
-/

attribute [local simp] Prod.slowPair Prod.torusCoord

noncomputable section
namespace NavierStokes
open HarmonicWaveInteraction
open scoped BigOperators ContDiff Topology
open HarmonicCalculus CorrectionState VariableGaugeMean PhysicalMeanDomain PeriodizedWaveBounds HarmonicFields ParticularWaveAssembly SignedWaveUpdate ErrorHarmonics HarmonicMeanInteraction LocalizedWaveBounds CommonCoverSolve MeanChartCompatibility Filter Function MeasureTheory Set WeightedClasses
-- === NavierStokes.HarmonicStructurePreservation ===
section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
namespace HarmonicStructurePreservation
open Finsupp HarmonicResidual
variable {a b : HarmonicBlock D}
theorem singleMode_contDiffOn {U} {b : HarmonicBlock D} (hb : ∀ n i, SmoothCoefficients U (b.velocity n i))
    (hphase : ∀ n, SmOn (b.phase n) U)
    j n i :
    SmOn (singleMode b j n · i) (liftDomain U) := by
  apply field_smoothOn _ $ hphase n
  intro l
  erw [single_apply]
  split_ifs
  exacts [(hb n i).realCoefficients j, contDiffOn_const]
theorem modeSolenoidal_addBlock_withCarrier {s c} {a b : HarmonicBlock D}
    (ha : ∀ n i, SmoothCoefficients s.domain $ a.velocity n i)
    (hb : ∀ n i, SmoothCoefficients s.domain $ b.velocity n i)
    (hphase : ∀ n, SmOn (a.phase n) s.domain)
    (hda : ModeSolenoidal s c a) (hdb : ModeSolenoidal s c $ withCarrier a b) :
    ModeSolenoidal s c (addBlock a b) := by
  intro j hj n p hp
  have hnb := (liftDomain_open s.isOpen_domain).mem_nhds hp
  rw [show singleMode (addBlock a b) j n = singleMode a j n + singleMode (withCarrier a b) j n by
    funext p i
    unfold singleMode vectorField field amplitude
    simp only [evaluate_single, blockAmplitude_addBlock]
    simp [addBlock, withCarrier, add_mul, blockAmplitude],
    divergence_add _ _ _ _ (fun i ↦ ((singleMode_contDiffOn ha hphase j n i).contDiffAt hnb).diffAt)
      (fun i ↦ ((singleMode_contDiffOn (b := withCarrier a b) hb hphase j n i).contDiffAt hnb).diffAt),
    hda j hj n p hp, hdb j hj n p hp, add_zero]
theorem zeroMode_addBlock
    (ha : ZeroMode a) (hb : ZeroMode b) : ZeroMode $ addBlock a b :=
  fun n i ↦ by simp [addBlock, ha n i, hb n i]
end HarmonicStructurePreservation
-- === NavierStokes.UniformBlockBounds ===
namespace UniformBlockBounds
variable {ι : Type*}
def pairCLM (j m : ℤ) : LinR ℂ ℂ :=
  (2 : ℝ)⁻¹ • ((if m = j then ContinuousLinearMap.id ℝ ℂ else 0) +
    if -m = j then (Complex.conjCLE : LinR ℂ ℂ) else 0)

theorem _root_.NavierStokes.WeightedJets.conjugatePair {I} {C : JetContext I D}
    {v loss} {a} (ha : WeightedJets C v loss a) j m :
    WeightedJets C v loss (fun i x ↦ conjugatePair j (a i) m x) :=
  (ha.clm $ pairCLM j m).congr_values fun i x ↦ by unfold pairCLM; split_ifs; all_goals simp_all [pair_apply, map_ofNat, div_eq_inv_mul]

theorem pair_sub_apply j m (a b : D → ℂ) x :
    conjugatePair j (fun y ↦ a y - b y) m x =
      conjugatePair j a m x - conjugatePair j b m x := by simp [pair_apply]; split_ifs; all_goals simp; all_goals ring

end UniformBlockBounds
end
-- === NavierStokes.UniformHarmonicInteraction ===
open MeanIncrementBounds Real
namespace UniformHarmonicInteraction
open LabelSumBounds WaveInteractionBounds HarmonicResidual
variable {M N} {D : Type} {ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {s : StripData D} {j}
def UniformVelocity (s : StripData D) (P : ι → ℕ → D → ℝ) (α : ℝ)
    (a : ι → HarmonicBlock D) : Prop :=
  ∀ i j, j ≠ 0 → UniformWaveClass s P α (fun l n x ↦ (a l).velocity n i j x)
open StripData.Jets
variable {κ α β} {P : ι → ℕ → D → ℝ} (c : Context D)
theorem blockAmplitude_uniform {a} (ha : UniformVelocity s P α a) (hj : j ≠ 0) i :
    UniformWaveClass s P α fun l n x ↦ amplitude (a l) j n x i := by
  simpa only [amplitude, blockAmplitude, realCoefficients_apply] using
    conj_average (ha i j hj) $ ha i (-j) $ neg_ne_zero.mpr hj
theorem transport_uniform (ho : OperatorBounds s c.operators κ) {a b} (ha : UniformVelocity s P α a) (hb : UniformVelocity s P β b) (ha0 : ∀ l, ZeroMode $ a l) (hb0 : ∀ l, ZeroMode $ b l) (hM : ∀ l, (a l).BandLimited M) (hPhiq : ∀ l n, SmOn ((a l).phase n) s.domain) (hdiv : ∀ l, ModeSolenoidal s c $ a l) (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x) (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1) m i :
    UniformWaveClass s P (α+β-κ)
      (fun l n x ↦ transport (contextFrame c n)
        ((a l).frequency n) ((a l).phase n) ((a l).angularFrequency n)
        (blockAmplitude (a l) n) (blockAmplitude (b l) n) i m x) := by
  -- expand the transport into ordered kernels and bound the squared weight by the wave weight
  refine UniformClass.congr (.mono_weight (.sum _ (fun _ _ _ ↦ mul_self_nonneg _) fun j _ ↦ ?_) fun i x hx ↦
    have hp := hP0 i.2 i.1 x hx.1
    mul_le_of_le_one_right (mul_nonneg (sqrt_nonneg _) hp)
      (mul_le_one₀ (sqrt_le_one.2 $ ho.weight_le_one x hx.1) hp $ hP1 i.2 i.1 x hx.1))
    fun l n x _ ↦ (transport_convolution _ _ _ _ _ (band_support_range $ band_realCoefficients $ (hM l).1 n ·) m x i).symm
  -- one ordered kernel: mode `j` of `a` against mode `m` of `b`
  generalize m - j = m
  show WeightedJets _ _ _ fun (p : ℕ × ι) x ↦ orderedKernel _ _ _ _ m (amplitude (a p.2) j p.1) (amplitude (b p.2) m p.1) x i
  rcases ne_or_eq j 0, ne_or_eq m 0 with ⟨hj | rfl, hm | rfl⟩
  · -- the solenoidal condition cancels the phase derivatives: the kernel is the stripped
    -- transport plus `m / j` times minus the stripped divergence times the `b` amplitude
    have ha' := blockAmplitude_uniform ha hj
    have hb' := blockAmplitude_uniform hb hm
    unfold UniformWaveClass UniformClass at ha' hb'
    have hk := ho.kappa_nonneg
    refine ((strippedTransport_jets (slowGeometry ho) (by linarith) (sub_le_self _ hk) (ha' 0) ha' hb' i).add $ sub_add_eq_add_sub α κ β ▸ mul
      ((((variable_deriv (ha' 0) $ (slowGeometry ho).radial_class.reindex _).add
        $ ((slowGeometry ho).div_radius (ha' 0)).mono_exponent $ sub_le_self α hk).add
          $ (variable_deriv (ha' 2) $ (slowGeometry ho).axial_class.reindex _).mono_exponent $ by linarith).neg.const_smul (m / j : ℝ)) $ hb' i).congr_on
      (fun _ ↦ s.isOpen_domain) fun ⟨n, l⟩ x hx ↦ ?_
    have had r := (ha' r).smoothAt (n, l) x ⟨hx, trivial⟩ |>.diffAt
    have hφ : HasFDerivAt (phaseAngle (a l) n) _ (x,0) :=
      ((((hPhiq l n).contDiffAt_open s.isOpen_domain hx).diffAt.hasFDerivAt.comp (x,0) hasFDerivAt_fst).const_mul _).add (hasFDerivAt_snd.const_mul _)
    have hs := hdiv l j hj n (x,0) hx
    simp only [show singleMode (a l) j n = vectorMode j (phaseAngle (a l) n) (amplitude (a l) j n ·.1) by
      funext y t
      simp [singleMode, vectorField, field, evaluate_single, vectorMode, mode, carrier, phaseAngle, -LaurentPolynomial.single_eq_C_mul_T], cylindricalDivergence, vectorMode, along_mode _ _ hφ.differentiableAt (DifferentiableAt.fun_comp' (x := (x, 0)) (had _) differentiableAt_fst),
      along_fst (p := (x,0)) _ (had _), along_angular_fst (p := (x,0)) (had _)] at hs
    simp [mode, orderedKernel, strippedTransport, along, hφ.fderiv, liftDirection, angularDirection, slowGeometry, contextFrame, derivativeCoefficient, phaseFactor] at hs ⊢
    linear_combination (norm := skip) -(m / j : ℂ) * amplitude (b l) m n x i *
        (carrier j (phaseAngle (a l) n) (x,0))⁻¹ * hs
    field_simp [hj, carrier_ne_zero]
    ring
  -- a vanishing mode gives a vanishing kernel
  all_goals exact WeightedJets.congr_values (.zero fun _ _ _ ↦ mul_self_nonneg _) fun p x ↦ by simp [*, amplitude_zero, orderedKernel_zero_left, orderedKernel_zero_right]
theorem interactionBlock_uniform {κ α β μ} {P : ι → ℕ → D → ℝ} c (ho : OperatorBounds s c.operators κ) (hkq : κ ≤ 1/2) (hmean : IncrementBounds s μ u.mean) (ha : UniformVelocity s P α a) (hb : UniformVelocity s P β b) (ha0 : ∀ l, ZeroMode $ a l) (hb0 : ∀ l, ZeroMode $ b l) (hM : ∀ l, (a l).BandLimited M) (hN : ∀ l, (b l).BandLimited N) (hPhiq : ∀ l n, SmOn ((a l).phase n) s.domain) (hda : ∀ l, ModeSolenoidal s c $ a l) (hdb : ∀ l, ModeSolenoidal s c $ withCarrier (a l) $ b l) (hNormal : ∀ i, LocalUnweighted s C 0
      $ fun n l x ↦ slowNormal ho (a l).phase n x i) (hFreq : LocalUnweighted s C (-(1/2))
      $ fun n l _ ↦ (a l).frequency n) (hAng : LocalUnweighted s C (-(1/2))
      $ fun n l _ ↦ ((a l).angularFrequency n : ℝ)) (hz : ∀ n l x, x ∈ s.domain → x ∉ C n l →
      ∀ i j, j ≠ 0 → (b l).velocity n i j =ᶠ[𝓝 x] fun _ ↦ 0) (hP0 : ∀ l n x, x ∈ s.domain → 0 ≤ P l n x) (hP1 : ∀ l n x, x ∈ s.domain → P l n x ≤ 1) (hj : j ≠ 0) (i) :
    UniformClass s (fun l n ↦ s.waveWeight (P l n))
      (min (β+μ-1/2) $ min (α+β-κ) $ 2*β-κ)
      (fun l n x ↦ (interactionBlock c u (a l) $ b l).velocity n i j x) := by
  let w l := withCarrier (a l) $ b l
  apply (((LocalizedMeanInteraction.uniform_realMeanCross_class hkq hmean (b := w) hb hNormal hFreq hAng hz hj i).mono_exponent $ min_le_left _ _).add
    $ (uniform_realCoefficients (fun l n ↦ nonlinearCoefficients c _ _ n i) (fun m ↦
      (((transport_uniform c ho ha hb ha0 hb0 hM hPhiq hda hP0 hP1 m i).mono_exponent $ by grind).add
        $ (transport_uniform c ho (a := w) hb ha hb0 ha0 hN hPhiq hdb hP0 hP1 m i).mono_exponent $ by grind).add
        $ (transport_uniform c ho (a := w) hb hb hb0 hb0 hN hPhiq hdb hP0 hP1 m i).mono_exponent $ by grind) j).mono_exponent
      $ min_le_right _ _).congr
  intro l n x hx
  simp [w, interactionBlock, nonconstant_apply_of_ne _ hj, realCoefficients_add]
end UniformHarmonicInteraction
-- === NavierStokes.RankStateBounds ===
namespace RankStateBounds
open MeanRankUpdate
def normalizedData (coord A B lam a b : ℝ) : RankData Plane where
  lambda := lam
  inner := a
  outer := b
  length := fun _ x ↦ sqrt $ chartQ coord ((0, x), 0)
  velocity := fun _ x ↦ chartQ coord ((0, x), 0) ^ (-A)
  coefficient := fun _ x ↦ shapedAmplitude B $ chartEta coord ((0, x), 0)
end RankStateBounds
-- === NavierStokes.LocalizedCurlRealization ===
namespace LocalizedCurlRealization
variable {D I} [NormedAddCommGroup D] [NormedSpace ℝ D]
theorem normalDot_real_smul (N : Space) (r : ℝ)
    a :
    normalDot N (r • a) = (r : ℂ) * normalDot N a := by
  unfold normalDot
  simp
  ring
variable (a : CopyData D I)
/-- Periodization preserves tangency when every contributing copy is tangent. -/
theorem common_amplitude_tangent (K : Cells D I)
    (hs : ∀ n i, support (a.cutoff n i) ⊆ K.carrier n i) (N : Space)
    {n x} (ht : ∀ i, x ∈ K.carrier n i →
      (a.localized i).amplitude n x = 0 ∨ normalDot N (a.amplitude n i x) = 0) :
    normalDot N (a.common.amplitude n x) = 0 := by
  rcases a.common_cover K hs with ⟨i, hi, ha, _⟩ | ⟨_, ha, _⟩ <;> rw [ha.eq_of_nhds]
  · rcases ht i hi with h | h
    · simp_all [normalDot]
    erw [normalDot_real_smul, h]
    simp
  simp [normalDot]

end LocalizedCurlRealization
-- === NavierStokes.NativePrincipalEquations ===
open TangentProjection
namespace NativePrincipalEquations
open CurlClassBounds LinearWaveBounds TorusInverse ParticularWaveBounds ModalCopy
theorem signed_coefficients_principal_at {D} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s} (a : WaveCoefficients D) dirs
    {H : ℕ → D → Mat2} {T R} {mask}
    {v Ndot : ℕ → D → Space}
    {A : ℕ → D → LinR Space Space} j n {x}
    (hsD : DfAt (signedScalar s H T R mask j n) x)
    (hvD : DfAt (v n) x)
    (hHf : FrozenAlong dirs.fast H)
    (hTf : FrozenAlong dirs.fast T)
    (hRf : FrozenAlong dirs.fast R)
    (hmf : FrozenAlong dirs.fast mask)
    (hfrequency : a.frequency n ≠ 0)
    (hode : along (dirs.fastField n) (v n) x =
      projectedRhs (a.normal s dirs n x) (Ndot n x) (v n x)
        (A n x $ v n x) 0
        (s.epsilon n * a.frequency n ^ 2 * ‖a.normal s dirs n x‖ ^ 2))
    (haction : complexify (A n x $ v n x) =
      LinearWaveResidual.shear (a.radius n) (a.frequencyBase n) (a.axialBase n)
        (dirs.radialField n) (complexify $ v n ·) x) :
    (coefficients a s dirs H T R mask
      v Ndot A j).principal s dirs n x = 0 := by
  simpa [coefficients, homogeneousCoefficients, WaveCoefficients.principal, WaveCoefficients.normal] using principal_eq_neg_source_of_projected _ _ hfrequency _ _ _ _ _ _ _ _ (signedVector s H T R mask v j n) _ _ 0 (hsD.smul hvD) (by
      erw [along_smul _ hsD hvD, show along _ (signedScalar s H T R mask j n) x = 0 by simp [along, GraphDirections.fastField, lineDeriv_eq (v := dirs.fast) hsD (hasDerivAt_const 0 $ signedScalar s H T R mask j n x) (fun t ↦ by
          simp [signedScalar, hHf n x t, hTf n x t, hRf n x t, hmf n x t])], zero_smul, zero_add, hode]
      simp [signedVector, WaveCoefficients.normal, projectedRhs, pressureCoefficient, inner_smul_right]
      module) $ by
      simp [signedVector]
      rw [shear_smul, haction]
variable {P D} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {s : StripData D} {dirs : GraphDirections D}
  {frame : ℕ → PrimaryODE.FrameData P}
  {source : ℕ → P × Plane → ComplexVector}
  {harmonic} {g : ℕ → Geometry} {cutoff : ℕ → Plane → ℝ} {L : Nseq} {U : ℕ → Frequency → Set (P × Plane)}
theorem complexCopyCoefficients_principal_at
    (view : LinR D (P × Plane)) (base : WaveCoefficients D) n k {x}
    (hr : ModalInputs (frame n) harmonic (realPart ∘ source n) (g n) k (U n k) (L n))
    (hi : ModalInputs (frame n) harmonic (imagPart ∘ source n) (g n) k (U n k) (L n))
    (hur : DfAt (modalCopy (frame n) harmonic (realPart ∘ source n) (g n) k) (view x))
    (hui : DfAt (modalCopy (frame n) harmonic (imagPart ∘ source n) (g n) k) (view x))
    (hxU : view x ∈ U n k) (hslot : ((g n).coordinates k (view x).2).2 ∈ Ioo 0 (L n))
    (hfrequency : base.frequency n ≠ 0)
    (hN : base.normal s dirs n x = (frame n).normal (framePoint (g n) k (view x)))
    (hd : (frame n).damping harmonic (framePoint (g n) k (view x)) =
      s.epsilon n * base.frequency n ^ 2 * ‖base.normal s dirs n x‖ ^ 2)
    (hfast : view (dirs.fastField n x) = (0, slotDirection $ g n))
    (hA : ∀ z,
      complexify (FrameCopy.baseOperator ((frame n).F (framePoint (g n) k (view x)))
        ((frame n).shear (framePoint (g n) k (view x))) z) =
        LinearWaveResidual.shear (base.radius n) (base.frequencyBase n) (base.axialBase n)
          (dirs.radialField n) (fun _ ↦ complexify z) x) :
    ((complexCopyData view base frame harmonic source g cutoff).raw k).principal s dirs n x =
      -source n (view x) := by
  apply complexCopy_principal_of_path
  all_goals assumption
end NativePrincipalEquations
-- === NavierStokes.GaugeMassPreservation ===
open LocalSignedRequest PressureStream
namespace GaugeMassPreservation
open GaugeAliasDecay
def ZeroMassesOn (U : Set Plane) (u : State MeanPoint) :=
  ∀ n s, s ∈ U → radialMoment 2 u.meanAng n s = 0 ∧
    radialMoment 1 u.meanAx n s = 0
open FourierAlias StateMomentBalances IntegratedMeanBalances RadialPullback in
theorem temporalStage_zeroMassesOn {coord} (U : SlowRegion coord) (g : GaugeData Plane) (ha : 0 < g.inner) (hd : 0 < g.exponent) (hell : ∀ n, g.length n = qLength coord) h index (axial : Plane × Plane) c (u : State MeanPoint) (hmth : ∀ n, ContinuousOn (u.meanAng n) $ slowDomain U.carrier) (hmz : ∀ n, ContinuousOn (u.meanAx n) $ slowDomain U.carrier) (hth : ∀ n, SmOn (u.thetaResidual c n) $ slowDomain U.carrier) (hz : ∀ n, SmOn (u.axialResidual c n) $ slowDomain U.carrier) (hpth : ∀ n, PeriodicOn U.carrier $ u.thetaResidual c n) (hpz : ∀ n, PeriodicOn U.carrier $ u.axialResidual c n) (hsz : ∀ n, SupportedGauge g.inner g.outer (qLength coord) U.carrier $ u.axialResidual c n)
    (hu : ZeroMassesOn U.carrier u) :
    ZeroMassesOn U.carrier (temporalStageState g h index axial c u) := by
  intro n s hs
  refine (hu n s hs).imp (.trans ?_) (.trans ?_) <;>
    simp only [state_radialMoment_eq]
  · exact congrArg (moment _) $ funext fun R ↦ have hc := continuous_torusPoint (R, s)
      (torusMean_add ((hmth n).comp_continuous hc fun _ ↦ hs) $
      (temporalAtIndex_contDiffOn _ _ _ U.isOpen (hth n) $ hpth n).continuousOn.comp_continuous hc fun _ ↦ hs).trans $
      add_eq_left.2 $ temporalAtIndex_zeroMean_on _ _ _ (hth n) (hpth n) R hs
  unfold IntegratedMeanBalances.radialMoment moment averaged
  congr 1
  ext R
  rcases eq_or_ne R 0 with rfl | hR
  · simp
  change _ * torusAverage (fun z ↦ u.meanAx n z +
    (temporalIncrementState ..).axial n z) _ = _
  simp only [temporalIncrementState, temporalPotential, hell]
  have hf := temporalAtIndex_contDiffOn h n (index n) U.isOpen (hz n) $ hpz n
  have hsg := temporalAtIndex_supportedGauge h n (index n) $ hsz n
  have hl := lpos U _ hs
  have h0 r := temporalAtIndex_zeroMean_on h n (index n) (hz n) (hpz n) r hs
  have hA := mul_pos hl ha
  have hAB := mul_lt_mul_of_pos_left g.inner_lt_outer hl
  have hY := continuous_torusPoint (R, s)
  have hf' := hf.continuousOn.comp_continuous hY fun _ ↦ hs
  have hF := freezeSlow_contDiff hs (contDiffOn_fst.fst.mul hf)
  have hFs := (hsg.mul_left (·.1.1)).freeze hs
  have hAc := (physicalAlias_contDiff hA hAB hd hF hFs (g.frequency n) (0, g.radialDirection)).continuous.comp hY
  exact congrArg _ $ .trans (congrArg torusMean $ funext fun Y ↦ congrArg (_ + ·) $
      (streamGamma_eq_desired_sub_alias ha g.inner_lt_outer hd _ _ hf hsg hs hR).trans $ congrArg _ $
      (div_eq_inv_mul ..).trans $ congrArg _ $ congrArg Prod.snd $
      ((compactReadouts_fiberLocal g.exponent (g.frequency n) (qLength coord · * g.inner) (qLength coord · * g.outer) g.radialDirection).freeze _ _).symm) $
    (torusMean_add ((hmz n).comp_continuous hY fun _ ↦ hs) (hf'.fun_sub $ hAc.fun_const_smul R⁻¹)).trans $ add_eq_left.2 $
    (torusMean_sub hf' (hAc.fun_const_smul _)).trans $ sub_eq_zero.2 $ (h0 R).trans ((torusMean_smul _ _).trans $ smul_eq_zero_of_right _ $
    torusAverage_physicalAlias_zero hA hAB hd _ hF hFs (fun r _ Y k ↦ congrArg (r * ·) $ temporalAtIndex_periodic _ _ _ _ r s Y k) $
      integral_eq_zero_of_ae $ .of_forall fun r ↦ (torusAverage_congr_slice fun _ ↦ by rfl).trans $ (torusAverage_weightedSource _ _).trans $ mul_eq_zero_of_right _ $ h0 r).symm
open GaugeDebtIncrement LocalRankDefect in
theorem rankStage_zeroMassesOn {coord} {U : SlowRegion coord} {g : GaugeData Plane}
    {r} {c : Context MeanPoint} {u : State MeanPoint}
    (ha : 0 < g.inner)
    (hg : RankGeometry g r U.carrier c u) (hm : RegularTriple U g.inner g.outer u.mean)
    (axial : Plane × Plane) (hu : ZeroMassesOn U.carrier u) :
    ZeroMassesOn U.carrier (rankStageState g r axial c u) := by
  obtain ⟨_, _, _, ha0, hab, _, _, hlo, hhi, _⟩ := qLength_reference_bounds U ha g.inner_lt_outer
  intro n x hx
  have hm' := hm.map (·.enlarge (fun _ ↦ hlo) fun _ ↦ hhi)
  have hr := hg.model_rows n hx
  exact (hu n x hx).imp (.trans ((barMoment_add_on hm'.angular (hg.rank_shell .angular) 2 n hx).trans $ add_eq_left.mpr $
      (barMoment_eq_integral fun _ _ ↦ rfl).trans hr.1))
    (.trans ((StateMomentBalances.radialMoment_congr_fiber 1 n x fun _ _ ↦ congrArg (_ + ·) $ hg.axial_exact_on U.isOpen axial n hx).trans $
      (barMoment_add_on hm'.axial (hg.rank_shell .axial) 1 n hx).trans $ add_eq_left.mpr $
      (barMoment_eq_integral fun _ _ ↦ rfl).trans $ by simpa using hr.2.1))
end GaugeMassPreservation
-- === NavierStokes.WaveStateRegularity ===
namespace WaveStateRegularity
open HarmonicResidual
variable {D} [NormedAddCommGroup D] [NormedSpace ℝ D]
def AngularSmooth Ω (u : Oscillation D) :=
  ∀ n i, SmOn (u n · i) $ liftDomain Ω
theorem AngularSmooth.add {Ω} {u v : Oscillation D}
    (hu : AngularSmooth Ω u) (hv : AngularSmooth Ω v) : AngularSmooth Ω (u + v) :=
  fun n i ↦ (hu n i).add $ hv n i
theorem bilinearCovariance_smooth [ProperSpace D] {Ω : Set D} (hOm : IsOpen Ω)
    {u v} (hu : AngularSmooth Ω u) (hv : AngularSmooth Ω v) i j :
    SmoothOn Ω (bilinearCovariance u v i j) :=
  fun n ↦ (ParametricRephase.intervalIntegral_contDiffOn_of_joint hOm (((hu n i).mul $ hv n j).mono $ prod_subset_preimage_fst ..) $ by positivity).div_const _
def WaveSupport {coord} (U : SlowRegion coord)
    a b (u : Oscillation MeanPoint) :=
  ∀ n θ i, SupportedGauge a b (qLength coord)
    U.carrier $ fun x ↦ u n (x, θ) i
variable {coord a b}
theorem bilinearCovariance_regular (U : SlowRegion coord)
    {u v : Oscillation MeanPoint}
    (hu : AngularSmooth (slowDomain U.carrier) u)
    (hv : AngularSmooth (slowDomain U.carrier) v)
    (hs : WaveSupport U a b u) i j :
    GaugeDebtIncrement.Regular U a b (bilinearCovariance u v i j) :=
  ⟨bilinearCovariance_smooth (slowDomain_open U.isOpen) hu hv i j, fun n x hx hn ↦ by
    by_contra hout
    simp_all [angularAverage, bilinearCovariance, fun θ ↦ by_contra $ hout ∘ hs n θ i x hx]⟩
end WaveStateRegularity
-- === NavierStokes.MeanStageRegularity ===
open LocalRankDefect
namespace MeanStageRegularity
open GaugeMomentBalances MeanStateRegularity MeanStateRegularity.MovingField DefectIncrementBounds GaugeDebtIncrement
variable {coord} {U : SlowRegion coord}
abbrev Scalar := ScalarField MeanPoint
namespace MovingField
variable {a b} {f : Scalar}
theorem streamPotential {g : GaugeData Plane} (hf : MovingField U g.inner g.outer f) (ha : 0 < g.inner) (hd : 0 < g.exponent)
    (hell : ∀ n, g.length n = qLength coord) :
    MovingField U g.inner g.outer
      (fun n ↦ streamPotential g.exponent g.inner g.outer (g.frequency n) (g.length n) g.radialDirection (f n)) :=
  funext hell ▸ ⟨fun n ↦ streamPotential_q_contDiffOn ha g.inner_lt_outer hd _ _
    (hf.smooth n) $ hf.supported n,
    fun n ↦ streamPotential_supportedGauge ha g.inner_lt_outer hd
      _
      (fun s hs ↦ qLength_pos U.coord_pos U.coord_lt_one $ U.time_pos s hs)
      (hf.supported n),
    fun n r s hs Y k ↦ congrArg (· / r) $ compactPrimitive_periodicOn (fun r s hs Y k ↦ congrArg (r * ·) $ hf.periodic n r s hs Y k) r s hs Y k⟩

theorem streamGamma (hf : MovingField U a b f)
    (ha : 0 < a) d (M : Nseq) (v : Plane) :
    MovingField U a b
      (fun n ↦ streamGamma (physicalSpeed d $ M n)
        ((0 : Plane), v) $ f n) := by
  convert! add (add (directional hf ((1, 0), 0)) $ coefficient_mul (directional hf ((0, 0), v)) ha (fun n x hx ↦ ((physicalSpeed_smooth d (M n) hx.1.ne').comp x
        contDiffAt_fst.fst).contDiffWithinAt) fun _ _ _ _ _ _ _ ↦ rfl) $ (by simpa [mul_comm] using coefficient_mul hf ha (fun _ ↦ contDiffOn_fst.fst.inv fun _ hx ↦ hx.1.ne') fun _ _ _ _ _ _ _ ↦ rfl) using 1
  funext n x
  exact congrArg (· + divideRadius (f n) x) $ by
    change rDeriv (f n) x (RadialSplit.point 1 $ physicalSpeed d (M n) x.1.1 • (0, v)) = _
    rw [show (RadialSplit.point 1 (physicalSpeed d (M n) x.1.1 • (0, v)) : MeanPoint) =
        ((1, 0), 0) + physicalSpeed d (M n) x.1.1 • ((0, 0), v) by simp]
    simp only [map_add, map_smul]
    rfl
end MovingField
open MovingField
theorem temporalIncrement_moving_of_residuals
    {g : GaugeData Plane} {c} {u : State MeanPoint}
    (ht : MovingField U g.inner g.outer $ u.thetaResidual c)
    (hz : MovingField U g.inner g.outer $ u.axialResidual c)
    (ha : 0 < g.inner) (hd : 0 < g.exponent) (hell : ∀ n, g.length n = qLength coord)
    (h : ℝ) index (axial : Plane × Plane) :
    MovingTriple U g.inner g.outer (temporalIncrementState g h index axial c u) :=
  let hp := streamPotential (temporal_shell h index hz) ha hd hell
  ⟨by simpa [temporalIncrementState, temporalPotential, streamBeta_smul, streamBeta, graphDz] using GaugeShell.band_mul (GaugeShell.neg $ directional hp _) c.epsilon, temporal_shell h index ht, streamGamma hp ha ..⟩
variable {g : GaugeData Plane} {r : RankData Plane} {c : Context MeanPoint} {u : State MeanPoint}
section
variable (H : PrimitiveData U g.inner g.outer c u) (ha : 0 < g.inner) (hd : 0 < g.exponent) (hell : ∀ n, g.length n = qLength coord) (hfixed : (reconstructState g c u).pressure = u.pressure) (h) (index : ℕ → ℕ) (axial : Plane × Plane)
include H ha hd hell hfixed
theorem temporalPotential_moving :
    MovingField U g.inner g.outer (temporalPotential g h index c u) :=
  streamPotential (temporal_shell h index (H.axial_reconstructed ha hd hell hfixed))
    ha hd hell

theorem temporalIncrement_moving :
    MovingTriple U g.inner g.outer
      $ temporalIncrementState g h index axial c u :=
  temporalIncrement_moving_of_residuals (H.theta ha)
    (H.axial_reconstructed ha hd hell hfixed) ha hd hell ..
theorem temporalStage_primitive :
    PrimitiveData U g.inner g.outer c
      $ temporalStageState g h index axial c u :=
  { H with mean := H.mean.updated (temporalIncrement_moving H ha hd hell hfixed h index axial) GaugeShell.add, covariance := by simpa [temporalStage_covariance] using H.covariance }
end
section
variable (hg : RankGeometry g r U.carrier c u) (hell : ∀ n, g.length n = qLength coord)
include hg hell
theorem rankDesired_moving :
    MovingField U g.inner g.outer
      (MeanRankUpdate.slowLift $ rankDesiredAxial r c u ·) := 
  ⟨(hg.rank_shell .axial).smooth, fun n x hx hn ↦ by
    have := hg.desired_supportedGauge n x hx hn
    have := hg.gauge_left n x.slowPair hx
    have := hg.gauge_right n x.slowPair hx
    simp_all
    grind, fun _ _ _ _ _ _ ↦ rfl⟩
theorem rankPotential_moving :
    MovingField U g.inner g.outer (rankPotential g r c u) :=
  streamPotential (rankDesired_moving hg hell) hg.primitive_inner_pos
    hg.exponent_pos hell

theorem rankIncrement_moving (axial : Plane × Plane) :
    MovingTriple U g.inner g.outer
      $ rankIncrementState g r axial c u :=
  let hp := rankPotential_moving hg hell
  ⟨by simpa [rankIncrementState, streamBeta_smul, streamBeta, graphDz] using GaugeShell.band_mul (GaugeShell.neg $ directional hp _) c.epsilon, have h := hg.rank_shell .angular; ⟨h.smooth, fun n ↦ (h.supported n).enlarge (hell n ▸ hg.gauge_left n) (hell n ▸ hg.gauge_right n), fun _ _ _ _ _ _ ↦ rfl⟩,
    streamGamma hp hg.primitive_inner_pos ..⟩
end
theorem rankStage_primitive (H : PrimitiveData U g.inner g.outer c u)
    (hg : RankGeometry g r U.carrier c u)
    (hell : ∀ n, g.length n = qLength coord) (axial : Plane × Plane) :
    PrimitiveData U g.inner g.outer c
      (rankStageState g r axial c u) :=
  { H with mean := H.mean.updated (rankIncrement_moving hg hell axial) GaugeShell.add, covariance := by simpa [rankStage_covariance] using H.covariance }
end MeanStageRegularity
-- === NavierStokes.CorrectionStep ===
namespace CorrectionStep
open PressureStream renaming Lift → PressureStreamLift open TorusInverse renaming vector → TorusInverseVector
open LinearWaveBounds renaming GraphDirections → LinearWaveBoundsGraphDirections, WaveCoefficients → LinearWaveBoundsWaveCoefficients open SignedMeanGain renaming Geometry → SignedMeanGainGeometry
open SignedMeanGain hiding Geometry
open WaveStateRegularity GaugeDebtIncrement RankStateBounds Finset HarmonicResidual LabelSumBounds MeanStateRegularity MeanStateRegularity.MovingField Operators LabelData PrimaryResidualClass StateMomentBalances ChartScales LinearWaveResidual ParticularWaveBounds HarmonicSourceSupport UniformHarmonicInteraction MovingMomentBounds TemporalMeanUpdate SignedStressPrimitive LocalizedMeanInteraction ContinuousLinearMap AxisymmetricResidualGrouping MeanStageRegularity RadialPullback MeanRankUpdate StripData.Jets State GaugeMomentBalances
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {I ι : Type} {L}
export HarmonicResidual (angularDirection)
export LiftedMeanResidual (radialDirection axialDirection timeDirection complexBase
  angularMeanVector)
export LabelSumBounds (SameCarrier AngularContinuous subBlock)
export HarmonicWaveInteraction (addBlock)
/-- The axisymmetric part of the excluded error is read at angle zero. -/
def aliasSlice (u : State D) : MeanVector D :=
  fun n z ↦ u.errors.aliasError n (z, 0)
theorem meanGoodResidual_of_lift c (u : State D) n x i
    (hb : Continuous fun θ ↦ u.errors.base n (x, θ) i)
    (hg : Continuous fun θ ↦ u.errors.gaussian n (x, θ) i)
    (ha : u.errors.aliasError = fun n z ↦ aliasSlice u n z.1)
    (hzero : angularMeanVector u.errors.gaussian = 0) :
    u.meanGoodResidual c n x i = u.reducedMeanResidual c n x i - aliasSlice u n x i := by
  have h1 : angularMeanVector u.errors.gaussian n x i = 0 := by simp_all
  have h2 : angularMeanVector u.errors.aliasError n x i = aliasSlice u n x i := ha ▸ SmoothLoop.angularMean_const (aliasSlice u n x i)
  show _ + realAngularMean _ - realAngularMean (fun θ ↦ _ + _ + _) = _
  rw [realAngularMean_add (hb.fun_add hg) $ by simp_all [continuous_const], realAngularMean_add hb hg]
  unfold angularMeanVector angularAverage realAngularMean period at *
  linarith

export LabelSumBounds (subBlock_band)
theorem addBlock_band
    (ha : a.BandLimited N) (hb : b.BandLimited M) :
    (addBlock a b).BandLimited $ max N M := by
  cases ha
  cases hb
  constructor
  all_goals
    intros
    exact .add (.mono (by simp_all) le_sup_left) $ .mono (by simp_all) le_sup_right

section
variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] (g)
def gaugeRefreshPressureAlias g
    c (old current : State $ PressureStreamLift S)
  :=
  { current with errors := { current.errors with aliasError :=
      current.errAlias + (pressureAliasState g c current - pressureAliasState g c old) } }
theorem updated_zeroTriple (m : Triple D) : updated m zeroTriple = m := by
  simp [updated, zeroTriple]

def gaugeWaveStage c (u : State $ PressureStreamLift S) w q e :=
  reconstructState g c (u.addIncrement zeroTriple 0 w q e)
end
abbrev contextRealBase := @LiftedMeanResidual.baseLift
/-- Use the context's directions directly for wave coefficients on its cylinder. -/
theorem harmonicResidual_eq_context {c} {s}
    (a : LinearWaveBoundsWaveCoefficients (D × ℝ)) n
    (he : s.epsilon n = c.epsilon n)
    (hr : a.radius n = c.radius ∘ Prod.fst)
    (hb : LinearWaveResidual.complexBase (a.radius n) (a.radialBase n)
      (a.frequencyBase n) (a.axialBase n) = complexBase c n) :
    a.harmonicResidual (productStrip s) (directions c) n =
      linearResidual (c.epsilon n) (c.radius ∘ Prod.fst)
        (radialDirection c n) angularDirection (axialDirection c n) (timeDirection c n)
        (complexBase c n) (vectorMode (a.frequency n) (a.phase n) $ a.amplitude n)
        (mode (a.frequency n) (a.phase n) $ a.pressure n) := by
  unfold LinearWaveBoundsWaveCoefficients.harmonicResidual
  erw [directions_radial, directions_axial he, directions_time he, he, hb, hr]
  rfl

theorem withCarrier_of_same (h : SameCarrier a b) :
    withCarrier a b = b := by
  cases a
  cases h
  aesop
structure PeriodizedSignedParameters (D I : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  base : LinearWaveBoundsWaveCoefficients $ D × ℝ
  directions : LinearWaveBoundsGraphDirections $ D × ℝ
  matrix : I → ℕ → D × ℝ → Mat2
  target : I → ℕ → D × ℝ → Vec2
  mask : I → ℕ → D × ℝ → ℝ
  fundamental : I → ℕ → D × ℝ → Space
  normalMotion : I → ℕ → D × ℝ → Space
  action : I → ℕ → D × ℝ → LinR Space Space
  cutoff : I → ℕ → D × ℝ → ℝ
  angularFrequency : ℕ → ℤ
  column : Fin 2
namespace PeriodizedSignedParameters
variable (p : PeriodizedSignedParameters D I) (s) (request)
def copyData : CopyData (D × ℝ) I :=
  let raw i := coefficients p.base (productStrip s) p.directions
    (p.matrix i) (p.target i) request (p.mask i) (p.fundamental i)
    (p.normalMotion i) (p.action i) p.column
  ⟨p.base, fun n i ↦ (raw i).amplitude n, fun n i ↦ (raw i).pressure n,
    fun n i ↦ p.cutoff i n, fun _ _ ↦ 0⟩
def exactBlock
 :=
  blockOfCoefficients
    ((copyData p s request).commonCorrected (productStrip s) p.directions)
    p.angularFrequency
def tangentBlock :=
  blockOfCoefficients (copyData p s request).common p.angularFrequency
def curlBlock := subBlock (exactBlock p s request) $ p.tangentBlock s request
def goodBlock :=
  coefficientBlock p.base.frequency (fun n x ↦ p.base.phase n (x,0)) p.angularFrequency
    (fun n x ↦ (copyData p s request).globalGood (productStrip s) p.directions n (x,0))
    $ fun _ _ ↦ 0
def gaussianBlock :=
  coefficientBlock p.base.frequency (fun n x ↦ p.base.phase n (x,0)) p.angularFrequency
    (fun n x ↦ (copyData p s request).globalGaussian p.directions n (x,0)) fun _ _ ↦ 0
end PeriodizedSignedParameters

structure ParticularParameters where
  frame : ℕ → PrimaryODE.FrameData SlowPoint
  geometry : ℕ → Geometry
  length : Nseq
  cutoff : ℕ → Plane → ℝ
  background : LinearWaveBoundsWaveCoefficients WavePoint
  directions : LinearWaveBoundsGraphDirections WavePoint
namespace ParticularParameters
variable (a : LinearWaveBoundsWaveCoefficients WavePoint) (r) (j : ℤ) (p : ParticularParameters) (s)

def readoutCarrier :=
  { a with
    phase := fullPhase r
    frequency n := (j : ℝ) * r.frequency n }

def copyData :=
  complexCopyData meanProjection (readoutCarrier p.background r j) p.frame j
    (blockSource r j) p.geometry p.cutoff
abbrev nativeStrip : StripData WavePoint := productStrip s
def wave :=
  (p.copyData r j).commonCorrected (nativeStrip s) p.directions
def updateBlock N :=
  assembledBlock N r.frequency r.phase r.angularFrequency
    (fun j n x ↦ (p.wave r j s).amplitude n $ zeroSection x)
    (fun j n x ↦ (p.wave r j s).pressure n $ zeroSection x)
def goodBlock N :=
  assembledBlock N r.frequency r.phase r.angularFrequency
    (fun j n x ↦ (p.copyData r j).globalGood (nativeStrip s) p.directions n
      $ zeroSection x) (fun _ _ _ ↦ 0)
def gaussianBlock N :=
  assembledBlock N r.frequency r.phase r.angularFrequency
    (fun j n x ↦ (p.copyData r j).globalGaussian p.directions n
      $ zeroSection x) (fun _ _ _ ↦ 0)
end ParticularParameters
theorem block_band_mono (h : HarmonicBlock.BandLimited b N) (hle : N ≤ M := by omega) : b.BandLimited M := by
  grind [HarmonicBlock.BandLimited, BandLimited]
/-- The label schedule and the carriers are fixed for the whole iteration. -/
structure CycleState {ι : Type} (L : ℕ → Finset ι) (b : ι → HarmonicBlock MeanPoint) where
  state : State MeanPoint
  velocity : ι → BlockCoefficients MeanPoint
  pressure : ι → ℕ → HarmonicFields.Coefficients MeanPoint
  gaussian : ι → BlockCoefficients MeanPoint
  residualBand : ℕ

section
variable {b : ι → HarmonicBlock MeanPoint}
namespace CycleState
protected abbrev labels (_ : CycleState L b) := L
variable (x : CycleState L b) (l)
def blocks :=
  { b l with velocity := x.velocity l, pressure := x.pressure l }
theorem sameCarrier : SameCarrier (x.blocks l) $ b l :=
  ⟨rfl, rfl, rfl⟩
end CycleState
structure CycleParameters (ι : Type) where
  baseContext : Context MeanPoint
  gauge : GaugeData Plane
  strip : StripData MeanPoint
  patch : Patch
  coordinate : ℝ
  timeExponent : ℝ
  commonIndex : ℕ → ℕ
  axial : Plane × Plane
  particular : ι → ParticularParameters
  signed : ι → PeriodizedSignedParameters MeanPoint Frequency
  rank : RankData Plane
namespace CycleParameters
variable (p : CycleParameters ι) (x0 : CycleState L b) (l)
def particularResidual :=
  residualBlock p.baseContext x0.state (x0.blocks l) (x0.gaussian l) 0
def particularBlock :=
  (particular p l).updateBlock (particularResidual p x0 l) p.strip x0.residualBand
def particularGaussianBlock :=
  (particular p l).gaussianBlock (particularResidual p x0 l) x0.residualBand
def particularVelocity : Oscillation MeanPoint :=
  fieldSum x0.labels fun l ↦ (particularBlock p x0 l).oscillation
def particularPressure : OscillatoryScalar MeanPoint :=
  fun n x ↦ ∑ l ∈ x0.labels n, (particularBlock p x0 l).oscillatoryPressure n x
def particularGaussian :=
  fieldSum x0.labels fun l ↦ (particularGaussianBlock p x0 l).oscillation
def afterParticular : State MeanPoint :=
  gaugeWaveStage p.gauge p.baseContext x0.state (particularVelocity p x0) (particularPressure p x0)
    ⟨0, particularGaussian p x0, 0⟩
def signedRequest :=
  fullRequest p.strip p.patch p.coordinate p.baseContext $ afterParticular p x0
def signedBlock :=
  (signed p l).exactBlock p.strip $ p.signedRequest x0
def signedGaussianBlock :=
  (signed p l).gaussianBlock p.strip $ signedRequest p x0
def signedVelocity :=
  fieldSum x0.labels fun l ↦ (signedBlock p x0 l).oscillation
def signedPressure :=
  fun n x ↦ ∑ l ∈ x0.labels n, (signedBlock p x0 l).oscillatoryPressure n x
def signedGaussian :=
  fieldSum x0.labels fun l ↦ (signedGaussianBlock p x0 l).oscillation
def afterSigned :=
  gaugeWaveStage p.gauge p.baseContext (afterParticular p x0)
    (p.signedVelocity x0) (signedPressure p x0) ⟨0, signedGaussian p x0, 0⟩
def temporalIncrement : Triple MeanPoint :=
  temporalIncrementState p.gauge p.timeExponent p.commonIndex p.axial p.baseContext $ afterSigned p x0
def afterTemporal : State MeanPoint :=
  temporalStageState p.gauge p.timeExponent p.commonIndex p.axial p.baseContext $ afterSigned p x0
def rankIncrement : Triple MeanPoint :=
  rankIncrementState p.gauge p.rank p.axial p.baseContext $ afterTemporal p x0
def afterRank : State MeanPoint :=
  rankStageState p.gauge p.rank p.axial p.baseContext $ afterTemporal p x0
def finalBlock :=
  addBlock (addBlock (x0.blocks l) $ particularBlock p x0 l) $ p.signedBlock x0 l
end CycleParameters
namespace CycleState
variable (p : CycleParameters ι) (x : CycleState L b)
def step : CycleState L b where
  state := gaugeRefreshPressureAlias p.gauge p.baseContext x.state $ p.afterRank x
  velocity l := (p.finalBlock x l).velocity
  pressure l := (p.finalBlock x l).pressure
  gaussian := fun l ↦ x.gaussian l + (p.particularGaussianBlock x l).velocity +
    (p.signedGaussianBlock x l).velocity
  residualBand := 2 * max x.residualBand 1
end CycleState
abbrev CycleRepresentation 
    (x : CycleState L b) :=
  Representation x.labels x.blocks x.gaussian 0 x.state (aliasSlice x.state)

theorem CycleRepresentation.alias_eq_lift 
    {x : CycleState L b} (H : CycleRepresentation x) :
    x.state.errors.aliasError = fun n z ↦ aliasSlice x.state n z.1 := by
  funext n z i
  simpa [ofBlock, aliasField, vectorField] using H.aliasError n z i

structure CoefficientBands {ι : Type} {L : ℕ → Finset ι} {b : ι → HarmonicBlock MeanPoint} (v : CycleState L b) : Prop where
  velocityPressure_half : ∀ l, (v.blocks l).BandLimited $ v.residualBand / 2
  gaussian : ∀ l n i, BandLimited (v.gaussian l n i) v.residualBand
theorem CoefficientBands.velocityPressure {ι} {L : ℕ → Finset ι} {b} {v : CycleState L b}
    (h : CoefficientBands v) l : (v.blocks l).BandLimited v.residualBand :=
  block_band_mono $ h.velocityPressure_half l
namespace CycleParameters
open CycleState
variable (p) (x0 : CycleState L b) (l) (hc : ∀ l, SameCarrier (x0.blocks l) $ signedBlock p x0 l)
theorem assembledBlock_band {N k Φ kp v q} : (assembledBlock (D := MeanPoint) N k Φ kp v q).BandLimited N := by
  constructor
  all_goals
    intros
    exact sum_induction _ (BandLimited · _) (fun _ _ ↦ BandLimited.add) (by simp [BandLimited])
      fun j hj ↦ (band_conjugatePair j _).mono $ by simp_all
theorem assembledBlock_zeroMode {N k Φ kp v q} : ZeroMode $ assembledBlock (D := MeanPoint) N k Φ kp v q := by
  simp [ZeroMode, funext_iff, assembledBlock, pair_apply, sum_add_distrib, apply_ite $ starRingEnd ℂ]
theorem particularBlock_band : (particularBlock p x0 l).BandLimited x0.residualBand :=
  assembledBlock_band
theorem next_oscillation :
    (x0.step p).state.oscillation = x0.state.oscillation + p.particularVelocity x0 + signedVelocity p x0 :=
  (add_zero _).trans $ add_zero _
theorem next_oscillatoryPressure :
    (x0.step p).state.oscillatoryPressure =
      x0.state.oscillatoryPressure + p.particularPressure x0 + signedPressure p x0 :=
  (add_zero _).trans $ add_zero _
theorem next_base_error : (x0.step p).state.errors.base = x0.state.errors.base := by
  show _ + 0 + 0 + 0 + 0 = _
  simp
theorem afterSigned_mean : (afterSigned p x0).mean = x0.state.mean :=
  (updated_zeroTriple _).trans $ updated_zeroTriple _
theorem next_mean :
    (x0.step p).state.mean = updated (updated x0.state.mean $ temporalIncrement p x0) (rankIncrement p x0) :=
  afterSigned_mean p x0 ▸ rfl
theorem particular_carrier : SameCarrier (x0.blocks l) $ particularBlock p x0 l :=
  ⟨rfl,rfl,rfl⟩
theorem next_aliasSlice :
    aliasSlice (x0.step p).state = aliasSlice x0.state +
      (fun n z ↦ temporalAliasState p.gauge p.timeExponent p.commonIndex p.baseContext (afterSigned p x0) n (z, 0)) +
      ((fun n z ↦ pressureAliasState p.gauge p.baseContext (afterRank p x0) n (z, 0)) -
        fun n z ↦ pressureAliasState p.gauge p.baseContext x0.state n (z, 0)) := by
  ext
  simp [aliasSlice, show (x0.step p).state.errAlias = _ + 0 + 0 + _ + 0 + _ from rfl]
section
include hc
theorem finalBlock_oscillation l :
    (finalBlock p x0 l).oscillation = (x0.blocks l).oscillation +
      (particularBlock p x0 l).oscillation + (signedBlock p x0 l).oscillation := by
  cases hc l
  ext
  simp_all [finalBlock, addBlock, HarmonicBlock.oscillation]
  rfl
theorem finalBlock_pressure l :
    (finalBlock p x0 l).oscillatoryPressure = (x0.blocks l).oscillatoryPressure +
      (particularBlock p x0 l).oscillatoryPressure + (signedBlock p x0 l).oscillatoryPressure := by
  cases hc l
  ext
  simp_all [finalBlock, addBlock, HarmonicBlock.oscillatoryPressure]
  rfl
end
theorem next_representation
    (hrep : CycleRepresentation x0)
    (hc : ∀ l, SameCarrier (x0.blocks l) $ signedBlock p x0 l) :
    CycleRepresentation (x0.step p) := by
  constructor
  rotate_right
  iterate 3 simp_all [next_oscillation, next_oscillatoryPressure, hrep.velocity, hrep.pressure,
    particularVelocity, signedVelocity, particularPressure, signedPressure, fieldSum, show (x0.step p).blocks = finalBlock p x0 from rfl,
    finalBlock_oscillation, finalBlock_pressure, sum_add_distrib, ofBlock, aliasField, vectorField,
    show (x0.step p).state.errAlias = _ + 0 + 0 + _ + 0 + _ from rfl, next_aliasSlice, hrep.alias_eq_lift, temporalAliasState, pressureAliasState]
  intros
  simp [hrep.gaussian, show (x0.step p).state.errGauss = _ + _ + _ + 0 + 0 from rfl, particularGaussian, signedGaussian, fieldSum, ← sum_add_distrib]
  refine sum_congr rfl fun l _ ↦ ?_
  cases ({ hc l with } : SameCarrier _ $ signedGaussianBlock p x0 l)
  simp_all [step, HarmonicBlock.oscillation, ofBlock, LabelData.gaussianField, vectorField]
  rfl
theorem next_coefficient_bands (h : CoefficientBands x0) :
    CoefficientBands $ x0.step p := by
  refine ⟨fun l ↦ block_band_mono (addBlock_band (addBlock_band (h.velocityPressure_half l) assembledBlock_band)
      $ coefficientBlock_band ..) ?_,
    fun l n i ↦ (((h.gaussian l n i).add $ assembledBlock_band.1 n i).mono ?_).add
      $ ((coefficientBlock_band ..).1 n i).mono ?_⟩
  all_goals
    simp [step]
    omega
def beforeSignedBlock :=
  addBlock (x0.blocks l) $ particularBlock p x0 l
def signedTangent :=
  (signed p l).tangentBlock p.strip $ signedRequest p x0
def signedCurl :=
  (signed p l).curlBlock p.strip $ signedRequest p x0
theorem beforeSignedBlock_represents
    (hrep : CycleRepresentation x0) :
    (afterParticular p x0).oscillation =
      fieldSum x0.labels (fun l ↦ (beforeSignedBlock p x0 l).oscillation) := by
  ext
  show (_ : ℝ) + _ = _
  simp [hrep.velocity, beforeSignedBlock, addBlock_oscillation, particular_carrier,
    fieldSum, particularVelocity, sum_add_distrib]
theorem signedVelocity_split :
    signedVelocity p x0 =
      fieldSum x0.labels (fun l ↦ (signedTangent p x0 l).oscillation) +
      fieldSum x0.labels (fun l ↦ (signedCurl p x0 l).oscillation) := by
  ext
  simp [signedCurl, PeriodizedSignedParameters.curlBlock, subBlock, HarmonicBlock.oscillation, fieldSum]
  exact eq_add_of_sub_eq' rfl
theorem particularBlock_zero : ZeroMode $ particularBlock p x0 l :=
  assembledBlock_zeroMode
theorem particularGaussianBlock_zero :
    ZeroMode $ particularGaussianBlock p x0 l :=
  assembledBlock_zeroMode
theorem signedGaussianBlock_zero :
    ZeroMode $ signedGaussianBlock p x0 l :=
  (coefficientBlock_zero_coefficient ..).1
end CycleParameters
namespace CycleRepresentation
variable {v : CycleState L b} (h : CycleRepresentation v)
include h
theorem gaussian_angularContinuous :
    AngularContinuous v.state.errors.gaussian := fun n x i ↦ by
  simp [h.gaussian]
  exact continuous_finsetSum _ fun l _ ↦ Complex.continuous_re.comp $ field_angular_continuous ..
theorem gaussianMean 
    (hk : ∀ l n, (v.blocks l).angularFrequency n ≠ 0)
    (hz : ∀ l n i, v.gaussian l n i 0 = 0) :
    angularMeanVector v.state.errors.gaussian = 0 := by
  ext n x i
  simp_rw [angularMeanVector, h.gaussian, ofBlock]
  exact (realAngularMean_sum fun l _ ↦ Complex.continuous_re.comp $ field_angular_continuous ..).trans $
    sum_eq_zero fun l _ ↦ (realAngularMean_field _ _ _ (hk l n) x).trans $ by simp_all
end CycleRepresentation
variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {p : PeriodizedSignedParameters D I} {s}
namespace PeriodizedSignedParameters
theorem raw_zero_of_mask request
    (n) (i) (x) (hm : mask p i n x = 0) :
    (copyData p s request).amplitude n i x = 0 ∧ (copyData p s request).pressure n i x = 0 :=
  by
  simp_all [copyData, coefficients, homogeneousCoefficients, signedVector,
    signedScalar, projectedPressure, TangentProjection.pressureCoefficient]
variable (p : PeriodizedSignedParameters D I) (s)
theorem exactBlock_zero 
    (request) :
    ZeroMode $ exactBlock p s request :=
  (coefficientBlock_zero_coefficient ..).1
theorem exactBlock_pressure_zero 
    (request) :
    ∀ n, (exactBlock p s request).pressure n 0 = 0 :=
  (coefficientBlock_zero_coefficient ..).2
end PeriodizedSignedParameters
end
section
variable {D ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (c : Context D) (a b)
def meanDivergence (m : Triple D) : ScalarField D :=
  fun n x ↦ c.operators.dr m.radial n x + m.radial n x / c.operators.radius x +
    c.operators.dz m.axial n x
def fullDivergence (u : State D) : OscillatoryScalar D :=
  fun n ↦ cylindricalDivergence (c.operators.radius ·.1)
    (radialDirection c n) angularDirection (axialDirection c n) $ u.totalVelocity c n
theorem meanDivergence_updated c {m d U}
    (hU : IsOpen U) (hm : SmoothTriple U m) (hd : SmoothTriple U d) n {x : D} (hx : x ∈ U) :
    meanDivergence c (updated m d) n x =
      meanDivergence c m n x + meanDivergence c d n x := by
  simp [meanDivergence, updated, dr_add hU _ hm.radial hd.radial n hx, dz_add hU _ hm.axial hd.axial n hx]
  ring

open LiftedMeanResidual in
theorem fullDivergence_parts c u {U}
    (hU : IsOpen U) (hb : SmoothTriple U c.base) (hm : SmoothTriple U u.mean)
    (hw : AngularSmooth U u.oscillation) n {z : D × ℝ} (hz : z ∈ liftDomain U) :
    let div := cylindricalDivergence (liftScalar c.radius) (radialDirection c n)
      LiftedMeanResidual.angularDirection $ axialDirection c n
    fullDivergence c u n z = div (baseLift c n) z + (meanDivergence c u.mean n z.1 +
      div (u.oscillation n) z) := by
  dsimp only
  let hnh := (liftDomain_open hU).mem_nhds hz
  have key {X} (hX : SmoothTriple U X) i : DfAt (tripleVector X n ·.1 i) z :=
    ((liftScalar_smooth $ tripleVector_smooth hX n i).contDiffAt hnh).diffAt
  have hw' i := ((hw n i).contDiffAt hnh).diffAt
  unfold fullDivergence
  erw [totalVelocity_eq, divergence_add _ _ _ _ (key hb) $ fun i ↦ (key hm i).fun_add $ hw' i,
    divergence_add _ _ _ _ (key hm) hw']
  have d := hm.map fun hf ↦ ((hf n).contDiffAt_open hU hz).diffAt
  congr 2
  unfold cylindricalDivergence
  erw [along_fst _ d.radial,
    along_angular_fst d.angular,
    along_fst _ d.axial]
  simp [meanDivergence, dr_eq_along, dz_eq_along, tripleVector]
  ring

def linearBlockField : Oscillation D :=
  fun n ↦ linearResidual (c.epsilon n)
    (c.radius ·.1) (radialDirection c n) angularDirection
    (axialDirection c n) (timeDirection c n) (contextRealBase c n)
    ((withCarrier a b).oscillation n) ((withCarrier a b).oscillatoryPressure n)

theorem linearGoodBlock_cancel_uniform
    (a b source good : ι → HarmonicBlock D)
    (g : ι → BlockCoefficients D)
    (hr : ∀ n, SmOn (contextFrame c n).radial s.domain)
    (hz : ∀ n, ContDiffOn ℝ ∞ (contextFrame c n).axial s.domain)
    (hB : SmoothTriple s.domain c.base)
    (hb : ∀ l n i, SmoothCoefficients s.domain $ (b l).velocity n i)
    (hp : ∀ l n, SmoothCoefficients s.domain $ (b l).pressure n)
    (hPhi : ∀ l n, SmOn ((a l).phase n) s.domain)
    (hkp : ∀ l n, (a l).angularFrequency n ≠ 0)
    (hs : ∀ l n i, ConjugateSymmetric $ (source l).velocity n i)
    (hg : ∀ l n i, ConjugateSymmetric $ (good l).velocity n i)
    (hgood : UniformVelocity s P γ good)
    (hcancel : ∀ l n x, x ∈ s.domain → ∀ θ i, linearBlockField c (a l) (b l) n (x,θ) i +
      (withCarrier (a l) $ source l).oscillation n (x,θ) i =
      (withCarrier (a l) $ good l).oscillation n (x,θ) i +
      (field (g l n i) ((a l).frequency n) ((a l).phase n)
        ((a l).angularFrequency n) (x,θ)).re) :
    ∀ i j, j ≠ 0 → UniformWaveClass s P γ (fun l n x ↦ (source l).velocity n i j x +
      (linearGoodBlock c (a l) (b l) $ g l).velocity n i j x) :=
  fun i j hj ↦ (hgood i j hj).congr fun l n x hx ↦ by
  let A := a l
  simp only [linearGoodBlock, nonconstant_apply_of_ne _ hj]
  refine coefficient_eq_of_field_eq_at _ (_ + _)
    (A.frequency n) (A.phase n) (hkp l n) j x fun θ ↦ ?_
  have he := field_linearResidual (p := (x, θ)) s.isOpen_domain _ (hr n) (hz n)
    (smoothCoefficients_constant $ tripleField_smooth hB n ·)
    (hb l n · |>.realCoefficients) (hp l n).realCoefficients (hPhi l n)
    (A.frequency n) (A.angularFrequency n) hx
  unfold vectorField at he
  have R {c : HarmonicFields.Coefficients D} (hc : ConjugateSymmetric c) : realCoefficients c = c := by
    ext
    simp_all [ConjugateSymmetric]
    ring
  rw [← R $ hs l n i, ← R $ hg l n i]
  simp [funext $ field_realCoefficients _ _ _ _] at he ⊢
  unfold HarmonicBlock.oscillation withCarrier at hcancel
  norm_cast
  grind [show (field (linearCoefficients c A (b l) n i) ..).re =
      linearBlockField c A (b l) n _ i by
    rw [← Complex.ofReal_re $ linearBlockField .., linearBlockField, ← linearResidual_ofReal, ← LiftedMeanResidual.complexBase_eq]
    exact congrArg Complex.re $ congrFun he i]
theorem meanStage_residual_uniform
    (ho : OperatorBounds s c.operators κ) (hkappa : κ ≤ 1/2)
    (u v) h (he : v.mean = updated u.mean h)
    (hbase : SmoothTriple s.domain c.base) (hm : SmoothTriple s.domain u.mean)
    (hh : IncrementBounds s H h) (b) (hb : UniformVelocity s P α b)
    (hNormal : ∀ i, LocalUnweighted s C 0
      $ fun n l x ↦ slowNormal ho (b l).phase n x i)
    (hFreq : LocalUnweighted s C (-(1/2)) fun n l _ ↦ (b l).frequency n)
    (hAng : LocalUnweighted s C (-(1/2)) fun n l _ ↦ ((b l).angularFrequency n : ℝ))
    (hz : ∀ n l x, x ∈ s.domain → x ∉ C n l →
      ∀ i j, j ≠ 0 → (b l).velocity n i j =ᶠ[𝓝 x] fun _ ↦ 0)
    (G A0 A1 : ι → BlockCoefficients D)
    (hA : ∀ l n i, BandLimited (A1 l n i - A0 l n i) 0)
    (hold : UniformVelocity s P γ fun l ↦ residualBlock c u (b l) (G l) $ A0 l)
    (hgamma : γ ≤ α + H - 1/2) :
    UniformVelocity s P γ fun l ↦ residualBlock c v (b l) (G l) $ A1 l :=
  fun i j hj ↦ ((hold i j hj).add $ (uniform_realMeanCross_class hkappa hh hb
    hNormal hFreq hAng hz hj i).mono_exponent hgamma).congr fun l n x hx ↦ by
    have hk {X} (hX : SmoothTriple s.domain X) k :=
      ((tripleField_smooth hX n k).contDiffAt_open s.isOpen_domain hx).diffAt
    have hzj := congrFun (Finsupp.notMem_support_iff.mp fun hmem ↦ hj $ by simpa using band_realCoefficients (hA l n i) j hmem) x
    let B := b l
    have hd k := nonlinear_mean_difference (contextFrame c n) (B.frequency n) (B.phase n) (B.angularFrequency n) (contextBase c n + stateMean u n) (tripleField h n) (blockAmplitude B n) (realCoefficients $ B.pressure n) (fun t ↦ (hk hbase t).add $ hk hm t) (hk hh.smooth) k i
    have h2 := congrArg (starRingEnd ℂ) $ hd $ -j
    simp [residualBlock, ofBlock, waveResidualCoefficients, residualCoefficients, nonconstant_apply_of_ne _ hj, show stateMean v n = stateMean u n + tripleField h n by
      funext x
      simp_all [stateMean, updated], add_assoc, meanCross] at hd hzj h2 ⊢
    unfold blockAmplitude at hd h2 ⊢
    linear_combination (hzj - hd j - h2) / 2
theorem meanIncrement_of_cumulative {m : Triple D}
    (h : CumulativeBounds s m) : IncrementBounds s (9/10) m := by
  grind
variable {D I ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] (a : ι → CopyData D I)
variable (j : ι × I)
abbrev jointRawBackground := (a j.1).background.backgroundOnly
def jointRawCoefficients := (a j.1).raw j.2
theorem uniform_localInput_of_coefficients
    {W : ι → ℕ → D → ℝ}
    {d}
    (h : InputGeometry s (fun n j ↦ C j.1 n j.2) κ d $ jointRawBackground a)
    (ha : UniformLocalJets s (fun l n x ↦ sqrt (s.zeta x)*W l n x)
      α C fun l ↦ (a l).amplitude)
    (hp : UniformLocalJets s (fun l n x ↦ sqrt (s.zeta x)*W l n x)
      (α+1/2) C fun l ↦ (a l).pressure) :
    InputBounds s (fun n j ↦ C j.1 n j.2)
      (fun n j x ↦ W j.1 n x) α κ d (jointRawCoefficients a) :=
  ⟨h, ha, hp⟩
variable (g : GaugeData Plane) (h) (index) (axial) (c : Context MeanPoint) (u : State MeanPoint) {coord cL cR : ℝ} (U : SlowRegion coord) (ha : 0 < g.inner) (hd : 0 < g.exponent) (hcL : 0 < cL) (hcR : 0 < cR) (ε L : Nseq) (scaleBounds : JetScaleBounds ε L) (hell : ∀ n, g.length n = qLength coord)
include hd hell
theorem meanStages_constructed {H β τ A B lam a b : ℝ}
    (hfixed : (reconstructState g c u).pressure = u.pressure)
    (hH : 9 / 10 ≤ H) (hk : 2 * κ ≤ 9 / 10)
    (hbx : β ≤ H + 1 - 2 * κ) (ht0 : 1 + τ ≤ H + 9 / 10 - 2 * κ)
    (hh : 0 ≤ h) (hscale : ∀ n, S n ≤ L n)
    (gap) (hgap : ∀ n, nativeIndex h n ≤ index n + gap)
    (hv : c.operators.vT = ((0, 0), TorusInverseVector .temporal))
    (hfast : ∀ n, c.operators.fastCoefficient n =
      Tg ^ index n * Q n ^ (1 + h))
    : let s := movingStripData U g.outer ha hcL hcR scaleBounds
    let slow := localSlowStripData U.isOpen scaleBounds
    let temporalState := temporalStageState g h index axial c u
    OperatorBounds s c.operators κ → BaseBounds s c.base → CumulativeBounds s u →
    PrimitiveData U g.inner g.outer c u →
    IsSlowOn U.carrier c.base.angular → IsSlowOn U.carrier c.base.axial →
    MeanClass s H (u.thetaResidual c) → MeanClass s H (u.axialResidual c) →
    MeanClass s β (meanBar $ u.thetaResidual c) → MeanClass s β (meanBar $ u.axialResidual c) →
    (∀ i, UnweightedClass slow H (fun n x ↦ debt c u n x i)) →
    let r := normalizedData coord A B lam a b
    RankGeometry g r U.carrier c temporalState → B ≠ 0 →
    g.inner < a → b < g.outer →
    IncrementBounds s H (updated
      (temporalIncrementState g h index axial c u)
      $ rankIncrementState g r axial c temporalState) ∧
    MeanClass s H ((rankStageState g r axial c temporalState).pressure - u.pressure) ∧
    CumulativeBounds s (rankStageState g r axial c temporalState) ∧
    DefectBounds slow τ c (rankStageState g r axial c temporalState) ∧
    MeanClass s β ((rankStageState g r axial c temporalState).thetaResidual c) ∧
    MeanClass s β
      ((rankStageState g r axial c temporalState).axialResidual c -
        fun n x ↦ temporalAliasState g h index c u n (x,0) 2) ∧
    MeanClass s H (temporalPotential g h index c u + rankPotential g r c temporalState) := by
  intro s slow temporalState ho hb hsigned P hV hG hctheta hcz hbartheta hbarz hdebt r hg hB hleft hright
  have R := P.mean.regular
  have W i j := regular $ P.covariance i j
  have hop := P.operators.regular
  have hbase := P.base.smooth
  -- One mean stage `v ↦ reconstructState g c (v.addIncrement d 0 0 0 e)`: pressure change and cumulative bounds.
  have stageBounds {v d} e (hfixed : (reconstructState g c v).pressure = v.pressure)
      (hu : CumulativeBounds s v)
      (R : RegularTriple U g.inner g.outer v.mean) (W : ∀ i j, Regular U g.inner g.outer $ v.covariance i j)
      (hi : IncrementBounds s H d) (Rd : RegularTriple U g.inner g.outer d) :
      let w := reconstructState g c $ v.addIncrement d 0 0 0 e
      MeanClass s H (w.pressure - v.pressure) ∧ CumulativeBounds s w := by
    intro w
    have he : w.covariance = v.covariance := by
      simp [w, addIncrement]
      rfl
    have h1 := R.gr ha hbase hop _ W
    have h2 := he ▸ (R.updated Rd).gr ha hbase hop _ W
    have hp : MeanClass s H $ w.pressure - v.pressure :=
      hfixed ▸ reconstructState_pressure_change_class (u := w) hd hell
        h2.1 h1.1 h2.2 h1.2 (by
          unfold State.gr
          rw [he]
          exact gr_change_mem ho hb hu.velocity hi hH _ (W · · |>.smooth · |>.mono fun _ ↦ And.left) hk)
    exact ⟨hp, ⟨hu.velocity.radial.add $ hi.radial.mono_exponent $ by linarith,
      hu.velocity.angular.add $ hi.angular.mono_exponent hH,
      hu.velocity.axial.add $ hi.axial.mono_exponent hH⟩, by
      simpa using hu.pressure.add $ hp.mono_exponent hH⟩
  -- Temporal stage.
  have ht := P.theta ha
  have hz := P.axial_reconstructed ha hd hell hfixed
  have hS := temporal_shell h index hz
  have hT := meanClass_temporalAtIndex_moving U ha hcL hcR ε L scaleBounds hh hscale hgap hz.smooth hz.periodic hcz
  have hstream := meanClass_streamPotential g.inner_lt_outer hd hS hT g.frequency fun _ ↦ g.radialDirection
  have radial {F} (hF : MeanClass s H F) := band_smul ((hF.directional ((0, axial.1), axial.2)).clm $ -.id ℝ ℝ) ho.epsilon
  have hi : IncrementBounds s H $ temporalIncrementState g h index axial c u := by
    have := radial hstream
    refine ⟨by simp [temporalIncrementState, temporalPotential, hell, streamBeta_smul, streamBeta] at this ⊢
               simpa, meanClass_temporalAtIndex_moving U ha hcL hcR ε L scaleBounds hh hscale hgap ht.smooth ht.periodic hctheta, class_congr (hT.sub $ meanClass_divideRadius_moving $
                   meanClass_compactAlias_of_total g.inner_lt_outer hd g.frequency _
                     (hS.radial_mul contDiff_id) (meanClass_radialMultiply_moving contDiff_id hT) (P := fun _ _ ↦ True) (fun _ _ _ ↦ trivial) id
                     (fun _ ↦ zero_le_one) zero_le_one (q := 0) (by simp) fun {c e} hc hce m ↦
                   have hce' := rpow_le_rpow hc.le hce.le hd.le
                   ⟨_, sub_nonneg.2 hce', fun n F hF hsF _ s A _ hjets j hj z hz ↦ by
                   simpa [mul_comm] using (transportIntegrals_jet_bound_fiber hce' g.radialDirection
                     (normalizeSource_contDiff hc hd hF) (normalizeSource_supported hc hce hd hsF)
                     (fun R hR Y ↦ hjets ((R, s), Y) ⟨hR, rfl⟩ j hj) hz).2⟩) fun n z hz ↦ by
      simp [temporalIncrementState, temporalPotential, hell]
      exact streamGamma_eq_desired_sub_alias ha g.inner_lt_outer hd _ _ (hS.smooth n) (hS.supported n) hz.1 $ ne_of_gt $ (div_pos_iff_of_pos_right $ lpos U _ hz.1).mp $ ha.trans hz.2.1.1⟩
  have hiReg := (temporalIncrement_moving_of_residuals ht hz ha hd hell h index axial).regular
  have hW' i j : SmoothOn s.domain _ := ((W i j).smooth · |>.mono fun _ ↦ And.left)
  obtain ⟨hp, htCum⟩ : MeanClass s H (temporalState.pressure - u.pressure) ∧ CumulativeBounds s temporalState :=
    stageBounds _ hfixed hsigned R W hi hiReg
  -- Rank stage, started from `temporalState`.
  have htMean := R.updated hiReg
  have htW := temporalStage_covariance g h index axial c u ▸ W
  have hf := axialFlux_change_mem ho hb hsigned.velocity hi hH
  have hsource := rank_update_unweightedClass (s := s) (A := A) (lam := lam) (a := a) (b := b)
      U.coord_pos U.coord_lt_one hB U.qlo_pos
      (fun z hz ↦ U.time_pos _ hz.1) (fun z hz ↦ U.q_mem _ hz.1)
      (fun z hz ↦ moving_radial_bounds ha hz.1 hz.2.1)
      $ lift_slow_jets s U.isOpen (fun _ ↦ And.left) $ WeightedJets.pi $ debt_mem_of_differences ha g.inner_lt_outer
        hcL hcR hop hbase R htMean W htW le_rfl hdebt ?_ ?_ ?_
  have hdesired := meanClass_of_movingSupport hleft hright (fun n ↦ (movingSupport_iff U).2 $ hg.desired_supportedGauge n) hsource.2
  have hrStream := meanClass_streamPotential g.inner_lt_outer hd (rankDesired_moving hg hell) hdesired g.frequency fun _ ↦ g.radialDirection
  have hrInc : IncrementBounds s H $ rankIncrementState g r axial c temporalState := by
    have := radial hrStream
    refine ⟨?_, meanClass_of_movingSupport hleft hright (fun n ↦ (movingSupport_iff U).2 $ (hg.rank_shell .angular).supported n) hsource.1, class_congr hdesired fun n z hz ↦ hg.axial_exact_on U.isOpen axial n hz.1⟩
    simp [rankIncrementState, streamBeta_smul, streamBeta, rankPotential, hell] at this ⊢
    simpa
  obtain ⟨hrp, hrCum⟩ := stageBounds ExcludedErrors.zero rfl htCum htMean htW hrInc
    (rankIncrement_moving hg hell axial).regular
  refine ⟨⟨hi.radial.add hrInc.radial, hi.angular.add hrInc.angular, hi.axial.add hrInc.axial⟩,
    sub_add_sub_cancel' _ u.pressure _ ▸ hp.add hrp, hrCum,
    rankStage_defectBounds hell hg
      hop hbase htMean.smooth (htMean.map (·.supported))
      (htW · · |>.smooth) (htW · · |>.supported) hV hG ho hb
      htCum.velocity hrInc hH ht0,
    class_congr ((hbartheta.add $ (thetaResidual_change_fast_mem ho hb hsigned.velocity hi hH _ hW' c.virtualTheta).mono_exponent hbx).add $
      (thetaResidual_change_fast_mem ho hb htCum.velocity hrInc hH _ hW' c.virtualTheta).mono_exponent hbx) ?_,
    class_congr ((hbarz.add $ (axialResidual_change_fast_mem ho hb hsigned.velocity hi hH _ hW' _ _
      c.virtualAxial hsigned.pressure.smooth hp).mono_exponent hbx).add $ (axialResidual_change_fast_mem ho hb htCum.velocity hrInc hH _ hW' _ _
      c.virtualAxial htCum.pressure.smooth hrp).mono_exponent hbx) ?_, by
    unfold temporalPotential rankPotential
    simp only [hell]
    exact hstream.add hrStream⟩
  iterate 2
    rintro n ⟨⟨R, p⟩, Y⟩ hx
    have sd {f} (hf : MeanClass s H f) (hs : IsSlowOn U.carrier f) : rDeriv (f n) ((R, p), Y) c.operators.vT = 0 :=
      hv ▸ lineDeriv_eq ((hf.smooth n).contDiffAt $ s.isOpen_domain.mem_nhds hx).diffAt (hasDerivAt_const 0 $ f n ((R, p), Y)) fun t ↦ by simp [hs n R p hx.1]
    have e1 := sd hrInc.angular fun _ _ _ _ _ ↦ rfl
    have e2 := sd hrInc.axial $ hg.axial_slow_on U.isOpen axial
    have hN := (slowDomain_open U.isOpen).mem_nhds hx.1
    have key {f x} (hf : MovingField U g.inner g.outer f) (hx : x ∈ slowDomain U.carrier) :
        fastAtIndex h n (index n) (temporalAtIndex h n (index n) (f n)) x = -centered (f n) x := by
      obtain ⟨c, _, hcs, hcf, he⟩ := exists_fiber_localization U.isOpen hx (hf.smooth n)
      simpa [fastAtIndex, graphDz, (((temporalAtIndex_fiberLocal h n _).germ he).eventuallyEq _ _).fderiv_eq, ((centered_fiberLocal.germ he).eventuallyEq _ _).self_of_nhds] using temporalAtIndex_fast_cancellation h n (index n) hcf (localize_periodic hcs $ hf.periodic n) x
    have c1 := key ht hx.1
    have c2 := key hz hx.1
    clear key
    have := rankStage_covariance g r axial c temporalState
    simp_all [temporalState, temporalStage_covariance, temporalStage_mean, fastTime, fastAtIndex, graphDz, centered, MeanMomentBounds.liftedTorusAverage, temporalAliasState, (show HasFDerivAt (temporalAxialDifference g h index c u n) _ _ from
      ((hS.smooth n).contDiffAt hN).diffAt.hasFDerivAt.sub ((hiReg.axial.smooth n).contDiffAt hN).diffAt.hasFDerivAt).fderiv, temporalIncrementState, State.thetaResidual, State.axialResidual, rankStageState, reconstructState, State.addIncrement] <;> linarith
  all_goals simp [State.gr, thetaAxialFlux, axialAxialFlux, temporalStage_covariance]
  exacts [gr_change_mem ho hb hsigned.velocity hi hH _ hW' hk, hf.1, hf.2]
end
theorem block_velocity_zero_germ_of_inputSupport {S}
    (hU : IsOpen U) (hS : ∀ n, IsClosed $ S n)
    {G A : BlockCoefficients MeanPoint}
    (hs : InputSupportOn U S b G A)
    (hr : ∀ n i, ConjugateSymmetric $ b.velocity n i) (n)
    (hx : x ∈ U) (hn : x ∉ S n) (i) (j) (hj : j ≠ 0) :
    b.velocity n i j =ᶠ[𝓝 x] fun _ ↦ 0 :=
  eventually_of_mem ((hU.sdiff $ hS n).mem_nhds ⟨hx, hn⟩)
    fun z hz ↦ by simpa [hr n i j z] using hz.elim $ hs.velocity n i j hj z
structure CycleAnalyticInvariant {ι : Type} (G : SignedMeanGainGeometry)
    (c : Context MeanPoint) (primary : ι → HarmonicBlock MeanPoint)
    (P : ι → ℕ → MeanPoint → ℝ) (labelCarrier : ι → ℕ → Set MeanPoint)
    {L : ℕ → Finset ι} (σ : ℝ) (x : CycleState L primary) : Prop where
  representation : CycleRepresentation x
  bands : CoefficientBands x
  realVelocity : ∀ l n i, ConjugateSymmetric $ (x.blocks l).velocity n i
  inputSupport : ∀ l, InputSupportOn G.domain (labelCarrier l)
    (x.blocks l) (x.gaussian l) 0
  zeroVelocity : ∀ l, ZeroMode $ x.blocks l
  zeroPressure : ∀ l n, (x.blocks l).pressure n 0 = 0
  zeroGaussian : ∀ l n i, x.gaussian l n i 0 = 0
  coefficientSmooth : ∀ l n i, SmoothCoefficients G.domain
    $ (x.blocks l).velocity n i
  pressureCoefficientSmooth : ∀ l n, SmoothCoefficients G.domain
    $ (x.blocks l).pressure n
  gaussianCoefficientSmooth : ∀ l n i, SmoothCoefficients G.domain
    $ x.gaussian l n i
  solenoidal : ∀ l, ModeSolenoidal G.strip c $ x.blocks l
  wave : ∀ i j, UniformWaveClass G.strip P (1/2)
    $ fun l n z ↦ (x.blocks l).velocity n i j z
  pressure : ∀ j, UniformWaveClass G.strip P 1
    $ fun l n z ↦ (x.blocks l).pressure n j z
  difference : ∀ i j, UniformWaveClass G.strip P (17/25)
    $ fun l n z ↦ (x.blocks l).velocity n i j z - (primary l).velocity n i j z
  cumulative : CumulativeBounds G.strip x.state
  covariance : ∀ i j, MeanClass G.strip 1 $ x.state.covariance i j
  residual : UniformVelocity G.strip P (1/2+σ)
    (fun l ↦ residualBlock c x.state (x.blocks l)
      (x.gaussian l) 0)
  mean : MeanResidualBounds G.strip σ c x.state
  baseErrorContinuous : ∀ n z, z ∈ G.strip.domain → ∀ i, Continuous fun θ ↦ x.state.errBase n (z, θ) i
  meanSolenoidal : ∀ n z, z ∈ G.strip.domain → meanDivergence c x.state.mean n z = 0
  debt : DefectBounds G.slowStrip σ c x.state
  primitives : PrimitiveData G.region G.patch.a G.patch.b c x.state
  pressure_reconstructed : (reconstructState G.gauge c x.state).pressure = x.state.pressure
  masses : GaugeMassPreservation.ZeroMassesOn G.region.carrier x.state
  gaussianFlat : ∀ β i j, UniformClass G.strip
    (fun _ _ z ↦ sqrt $ G.strip.zeta z) β
    $ fun l n z ↦ x.gaussian l n i j z
  axisFlat : ∀ β, MeanClass G.strip β $ aliasSlice x.state
namespace CycleAnalyticInvariant
variable {ι : Type} {G c primary P labelCarrier} {L : ℕ → Finset ι} {σ} {x : CycleState L primary}
  (H : CycleAnalyticInvariant G c primary P labelCarrier σ x) (hk : ∀ l n, (primary l).angularFrequency n ≠ 0)
theorem carrier (_ : CycleAnalyticInvariant G c primary P labelCarrier σ x) l :
    SameCarrier (x.blocks l) (primary l) := by tauto
include H
theorem sourceBand l :
    (residualBlock c x.state (x.blocks l) (x.gaussian l)
      0).BandLimited x.residualBand :=
  have hv := H.bands.velocityPressure_half l
  block_band_mono ⟨fun n i ↦ (ofBlock _ _ 0 n).waveResidualCoefficients_band _ _ _
    (band_realCoefficients $ hv.1 n ·)
    (band_realCoefficients $ hv.2 n) (H.bands.gaussian l n) (fun _ ↦ band_zero _) i,
    fun n ↦ band_zero _⟩
include hk
theorem meanGood_eq_reduced_sub {n z}
    (hz : z ∈ G.strip.domain) i :
    x.state.meanGoodResidual c n z i = x.state.reducedMeanResidual c n z i - aliasSlice x.state n z i :=
  meanGoodResidual_of_lift c _ n z i (H.baseErrorContinuous n z hz i)
    (H.representation.gaussian_angularContinuous n z i) H.representation.alias_eq_lift $ H.representation.gaussianMean hk H.zeroGaussian
theorem raw_mean_bounds :
    MeanClass G.strip (1+σ) (x.state.thetaResidual c) ∧
    MeanClass G.strip (1+σ) (x.state.axialResidual c) := by
  refine ⟨class_congr (H.mean.angular.add $ (H.axisFlat _).clm $ proj 1) ?_,
    class_congr (H.mean.axial.add $ (H.axisFlat _).clm $ proj 2) ?_⟩
  all_goals
    intro n z hz
    simp_all [H.meanGood_eq_reduced_sub hk, reducedMeanResidual]
end CycleAnalyticInvariant
structure WaveStageGain (G : SignedMeanGainGeometry) (c : Context MeanPoint)
    (u v : State MeanPoint) (γ : ℝ) : Prop where
  primitive : PrimitiveData G.region G.patch.a G.patch.b c v
  pressure : MeanClass G.strip γ $ v.pressure - u.pressure
  theta : MeanClass G.strip γ $ v.thetaResidual c
  axial : MeanClass G.strip γ $ v.axialResidual c
  debt : ∀ i, UnweightedClass G.slowStrip γ fun n x ↦ debt c v n x i
/-- Either wave correction uses the same covariance and pressure estimates. -/
theorem waveStage_mean_gain (G : SignedMeanGainGeometry)
    (c : Context MeanPoint) (u : State MeanPoint) (w : Oscillation MeanPoint)
    (q : OscillatoryScalar MeanPoint) (gaussian : Oscillation MeanPoint)
    (H : PrimitiveData G.region G.pa G.pb c u)
    (hfixed : (reconstructState G.gauge c u).pressure = u.pressure)
    (ho : OperatorBounds G.strip c.operators κ)
    (hth : MeanClass G.strip α $ u.thetaResidual c)
    (hz : MeanClass G.strip α $ u.axialResidual c)
    (hdebt : ∀ i, UnweightedClass G.slowStrip α fun n x ↦ debt c u n x i)
    (hX : ∀ i j, MovingField G.region G.pa G.pb
      $ covarianceIncrement u.oscillation w i j)
    (hXC : TensorClass G.strip α $ covarianceIncrement u.oscillation w) :
    WaveStageGain G c u (waveStage G.gauge c u w q gaussian) (α-κ) := by
  have hsub := G.strip_subset
  have hb := H.base.smooth
  have hbs := smoothTriple_mono hb fun x hx ↦ ⟨G.strip_radius_pos hx, hsub hx⟩
  rcases G with ⟨coord, U, ⟨a, b, _, _, ha⟩, cL, cR, hcL, hcR, ε, L, scaleBounds, g, ⟨⟩, ⟨⟩, hd, hell⟩
  let s := movingStripData U g.outer ha hcL hcR scaleBounds
  have hop := H.operators.regular
  have hm := H.mean.regular
  have hW := (regular $ H.covariance · ·)
  have hR := (regular $ hX · ·)
  have hXs i j := (hXC i j).smooth
  have hgu := hm.gr ha hb hop _ hW
  have hvm := waveStage_mean_regular g c w q gaussian hm
  have hvW := waveStage_covariance_regular g c w q gaussian hW hR
  have hgv := hvm.gr ha hb hop _ hvW
  have hgr := class_congr (radialCovarianceChange_mem ho hXC) fun n x hx ↦
    waveStage_gr_agree ha g c w q gaussian hb hm hW hR n hx.1
  have hp : MeanClass s (α-κ) $ pressureChange g c u w q gaussian := by
    simpa [pressureChange, waveStage, hfixed] using
      reconstructState_pressure_change_class hd hell
        hgv.smooth hgu.smooth hgv.supported hgu.supported hgr
  have hms := smoothTriple_mono hm.smooth hsub
  have hWs i j n := ((hW i j).smooth n).mono hsub
  have hle := sub_le_self α ho.kappa_nonneg
  exact ⟨H.waveStage g w q gaussian hX, hp,
    class_congr ((hth.mono_exponent hle).add $ thetaCovarianceChange_mem ho hXC) fun n x hx ↦
      eq_add_of_sub_eq' $ waveStage_theta_change s.isOpen_domain g q gaussian hbs hms hWs hXs n hx,
    class_congr ((hz.mono_exponent hle).add $ (axialCovarianceChange_mem ho hXC).add $
      (ho.dz hp).mono_exponent $ le_add_of_nonneg_right zero_le_one) fun n x hx ↦
      eq_add_of_sub_eq' $ waveStage_axial_change s.isOpen_domain g c u w q gaussian hbs hms hWs hXs (fun n ↦ ((H.pressure ha hd hell hfixed).smooth n).mono hsub) hp.smooth n hx,
    by
        refine debt_mem_of_differences ha g.inner_lt_outer hcL hcR hop hb hm hvm hW hvW hle hdebt hgr ?_ ?_
        all_goals
          simp [thetaAxialFlux, axialAxialFlux, waveStage_mean]
          exact (hXC _ _).mono_exponent hle⟩
def OscillationPeriodic (U : Set Plane) (w : Oscillation MeanPoint) :=
  ∀ n R s, s ∈ U → ∀ θ, SmoothFourierData.UnitPeriodic (fun Y ↦ w n (((R, s), Y),θ))
theorem covarianceIncrement_moving (U : SlowRegion coord)
    (hu : AngularSmooth (slowDomain U.carrier) u)
    (hw : AngularSmooth (slowDomain U.carrier) w)
    (hs : WaveSupport U a b w)
    (hup : OscillationPeriodic U.carrier u) (hwp : OscillationPeriodic U.carrier w) (i j) :
    MovingField U a b $ covarianceIncrement u w i j :=
  have ho := slowDomain_open U.isOpen
  have hv := hu.add hw
  ⟨(bilinearCovariance_smooth ho hv hv i j).add (bilinearCovariance_smooth ho hu hu i j).neg, fun n x hx hn ↦ by
    by_contra hout
    simp [covarianceIncrement, bilinearCovariance, angularAverage, fun θ r ↦ of_not_not $ hout ∘ hs n θ r x hx] at hn,
    fun n R s hs Y k ↦ by simp [covarianceIncrement, bilinearCovariance, angularAverage, hup n R s hs _ Y, hwp n R s hs _ Y]⟩
variable (hu : OscillationPeriodic U u) (hw : OscillationPeriodic U w)
include hu hw
theorem OscillationPeriodic.add : OscillationPeriodic U $ u+w :=
  fun n R s hs θ Y ↦ by simp [hu n R s hs θ Y, hw n R s hs θ Y]
theorem OscillationPeriodic.bilinearCovariance :
    Periodic U $ bilinearCovariance u w i j :=
  fun n R s hs Y k ↦ by simp [CorrectionState.bilinearCovariance, angularAverage, hu n R s hs _ Y, hw n R s hs _ Y]
end CorrectionStep
-- === NavierStokes.ClosedNativeWaveIdentities ===
namespace ClosedNativeWaveIdentities
export HarmonicCalculus (contDiffAt_along)
export LinearWaveResidual (linearResidual_mode_split_at)
export CurlClassBounds (GeometryAt phaseNormal_contDiffAt)
open LinearWaveBounds Complex CopyAngularInvariance LinearWaveResidual WaveCoefficients LocalizedCurlRealization LabelSupportPreservation GraphDirections Invariant CurlClassBounds
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {s : StripData D} {d : GraphDirections D} {I : Type} {a : CopyData D I}
namespace AngularData
variable {n}
theorem commonCorrected_invariant s
    (g : ∀ i, AngularDataAt (a.raw i) d (a.cutoff · i) n) (i : I) :
    Invariant d.angular ((a.commonCorrected s d).amplitude n) :=
  realizedCoefficient_invariant (g i).radius (g i).radial_field (const _) (const _) (g i).phase.choose_spec
    (tsum_invariant fun i ↦ (g i).cutoff.map₂ (g i).amplitude (· • ·)) _
theorem common_pressure_invariant
    (g : ∀ i, AngularDataAt (a.raw i) d (a.cutoff · i) n) :
    Invariant d.angular (a.common.pressure n) :=
  tsum_invariant fun i ↦ (g i).cutoff.map₂ (g i).pressure (· * ·)
theorem globalGood_invariant s
    (g : ∀ n i, AngularDataAt (a.raw i) d (a.cutoff · i) n) n :
    Invariant d.angular (a.globalGood s d n) := tsum_invariant (g n · |>.constructedGood s)
theorem globalGaussian_invariant
    (g : ∀ i, AngularDataAt (a.raw i) d (a.cutoff · i) n)
    (hf : Invariant d.angular $ a.source n) :
    Invariant d.angular (a.globalGaussian d n) :=
  (tsum_invariant fun i ↦
    ((g i).cutoff.along $ const _).map₂ (g i).amplitude (· • ·)).map₂
    ((tsum_invariant fun i ↦ (g i).cutoff).map₂ hf fun r f ↦ (1 - r) • f) (· + ·)
end AngularData
structure RawJetsAt (a : WaveCoefficients D) (s : StripData D) (d : GraphDirections D)
    (ψ : ℕ → D → ℝ) (n : ℕ) (x : D) : Prop where
  geometry : GeometryAt (a.radius n) (d.radialField n) (fun _ ↦ d.angular) (d.axialField s n) x
  phase : SmAt (a.phase n) x
  radial_base : DfAt (a.radialBase n) x
  frequency_base : DfAt (a.frequencyBase n) x
  axial_base : DfAt (a.axialBase n) x
  amplitude : SmAt (a.amplitude n) x
  pressure : DfAt (a.pressure n) x
  cutoff : SmAt (ψ n) x
  normal_ne : a.normal s d n x ≠ 0
namespace RawJetsAt
variable {a : WaveCoefficients D} {ψ : ℕ → D → ℝ} {n x} (h : RawJetsAt a s d ψ n x)
include h
theorem curlCorrection : SmAt ((a.withCutoff ψ).curlCorrection s d n) x :=
  let G := h.geometry
  curlRemainder_contDiffAt _ (G.radius_smooth.inv G.radius_ne) G.radial_smooth
    G.angular_smooth G.axial_smooth $ normalCoefficient_contDiffAt (phaseNormal_contDiffAt G.radius_smooth G.radius_ne G.radial_smooth G.angular_smooth G.axial_smooth h.phase) (h.cutoff.smul h.amplitude) h.normal_ne
theorem cancellation (g : AngularDataAt a d ψ n) (source : ℕ → D → ComplexVector)
    (hsolve : ψ n x • (a.principal s d n x + source n x) = 0) :
    (a.corrected s d ψ).harmonicResidual s d n x +
        (source n x · * carrier (a.frequency n) (a.phase n) x) =
      (fun j ↦ (a.constructedGood s d ψ n x j + excludedSlotError d ψ a.amplitude source n x j) *
        carrier (a.frequency n) (a.phase n) x) := by
  let b := a.corrected s d ψ
  let G := h.geometry
  refine (congrArg (· + _) $ linearResidual_mode_split_at _ _
      _ _ G.radial_smooth G.angular_smooth G.axial_smooth
      h.phase (contDiffAt_pi.mp $ (h.cutoff.smul h.amplitude).add h.curlCorrection) G.radius_smooth.diffAt
      h.radial_base h.frequency_base h.axial_base G.radius_ne G.radial_radius
      ((base_invariant g.radius g.radial_base g.frequency_base g.axial_base).component · |>.directional_zero x)
      (fun i ↦ .of_forall ((g.corrected_amplitude s).component i).directional_zero)
      ((eventually_differentiableAt h.phase).mono fun _ ↦ g.phase.choose_spec.directional_eq)
      ((ofRealCLM.differentiableAt.comp x h.cutoff.diffAt).mul h.pressure)
      ((g.corrected_pressure s).directional_zero x)).trans $ funext fun i ↦ (add_mul ..).symm.trans $
      congrArg (· * _) $ congrFun (?_ : b.principal s d n x + b.remainder s d n x + source n x = a.constructedGood s d ψ n x + excludedSlotError d ψ a.amplitude source n x) i
  have ha i := (contDiffAt_pi.mp h.amplitude i).diffAt
  ext j
  change _ = _ + b.remainder s d n x j + _
  have := congrFun hsolve j
  simp only [b, corrected, addAmplitude, WaveCoefficients.principal,
    LinearWaveResidual.principal, Pi.add_apply, along_add _ (show DfAt ((a.withCutoff ψ).amplitude n · j) x from h.cutoff.diffAt.fun_smul (ha j)) (contDiffAt_pi.mp h.curlCorrection j).diffAt]
  fin_cases j <;> simp only [principalVelocity, WaveCoefficients.principal,
    LinearWaveResidual.principal, withCutoff, shear,
    Pi.add_apply, Pi.smul_apply, along_smul _ h.cutoff.diffAt (ha _),
    excludedSlotError, Dfast] at this ⊢ <;> push_cast [real_smul, Pi.zero_apply] at this ⊢ <;> linear_combination this
end RawJetsAt
theorem native_divergence_zero_at n i x (h : RawJetsAt (a.raw i) s d (a.cutoff · i) n x)
    (hK : a.freq n ≠ 0)
    (ht : GermEq x (fun y ↦ normalDot (a.background.normal s d n y) $ a.amplitude n i y) fun _ ↦ 0) :
    waveDivergence a.background s d n ((a.corrected s d i).amplitude n) x = 0 := by
  apply realizedCoefficient_divergence_at hK h.geometry h.phase (h.cutoff.smul h.amplitude) h.normal_ne
  filter_upwards [ht] with y hy
  erw [normalDot_real_smul, hy, mul_zero]
theorem cancellation_of_exterior_germ (a : CopyData D I)
    s d {n} {i} {x}
    (h : (a.cutoff n i =ᶠ[𝓝 x] fun _ ↦ 0) ∨ (a.amplitude n i =ᶠ[𝓝 x] fun _ ↦ 0) ∧
      (a.pressure n i =ᶠ[𝓝 x] fun _ ↦ 0) ∧ (a.source n =ᶠ[𝓝 x] fun _ ↦ 0)) :
    (a.corrected s d i).harmonicResidual s d n x +
        (a.source n x · * carrier (a.freq n) (a.phase n) x) =
      (fun j ↦ (a.localGood s d n i x j + a.localGaussian d n i x j) *
        carrier (a.freq n) (a.phase n) x) := by
  obtain ⟨ha, hp⟩ := localized_zero_of_alternative a $ h.imp_right (And.imp_right And.left)
  obtain ⟨_, hc, hgood⟩ := wave_outputs_zero_germs s d ha hp
  rw [(harmonicResidual_zero_germ (a.corrected s d i) s d hc hp).eq_of_nhds,
    show a.localGood s d n i x = 0 from hgood.eq_of_nhds]
  rcases h with h | ⟨hu, -, hf⟩
  · simp [CopyData.localGaussian, (a.localTail_zero_germ d h).eq_of_nhds, h.eq_of_nhds]
  · simp [(a.localGaussian_zero_of_fields d hu hf).eq_of_nhds, hf.eq_of_nhds]
end ClosedNativeWaveIdentities
end NavierStokes
end
