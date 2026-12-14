import NavierStokes.LeadingStressWeights
import PDE.FourierElliptic.HarmonicCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Slow-base residuals and correction states

The slow-base residual and stress force in similarity charts, the constructed and
entrance-aligned slow bases, mean-field increments and rank updates, the correction state
(mean, oscillation, errors, harmonic blocks), and the grouping of residuals into labelled
harmonic blocks.
-/

open scoped ContDiff Topology ComplexConjugate
namespace NavierStokes
open RadialAlias ProblemStatement
noncomputable section
open Filter Function MeasureTheory Set Real ActiveAnnulusWeight AssembledSlowBase GlobalSlowProfiles LeadingStress SlowExpansionResidual
-- === NavierStokes.BaseResidual ===
open AxisymmetricResidual SlowBorelBase
namespace BaseResidual
open SlowResidualMatching AxisymmetricFields CoordinateAlgebra SpatialCurl ContinuousLinearMap ResidualStability
open SimilarityProfile (isOpen_physicalDomain pullback pullback_smoothAt)
open DiagonalResidual
variable {r M theta axial w H} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
open SolenoidalDiagonal in
theorem slowSum_eq_leading_of_positive_zero a h q {f : ℕ → Inner → V} (hz : ∀ j, 0 < j → f j w = 0) :
    slowSum a h f (q, w) = f 0 w := by
  unfold slowSum positiveSum potentialSum cutStage positiveCoefficient powerCoefficient
  simp_all +contextual [ite_apply, pos_iff_ne_zero]
def past : Set SpaceTime := Iio 1 ×ˢ univ
def profilePast : Set Chart := Iio 1 ×ˢ univ
theorem past_isOpen : IsOpen past := isOpen_Iio.prod isOpen_univ
theorem profilePast_isOpen : IsOpen profilePast := isOpen_Iio.prod isOpen_univ
def cartesianMonomial (h b : ℝ) (f : Inner → ℝ) (z : SpaceTime) :=
  pullback h b f $ profilePoint z.1 z.2
def liftProfile (F : Chart → ℝ) (z : SpaceTime) :=
  F $ profilePoint z.1 z.2
open JetBounds in
theorem profile_jet_bound {F} (hF : SmOn F profilePast) (hK : IsCompact K) (m) :
    ∃ D, 0 < D ∧ ∀ z ∈ K, z.1 < 1 → ∀ C, (∀ i ≤ m, ‖jDeriv i F (profilePoint z.1 z.2)‖ ≤ C) →
      ‖jDeriv m (liftProfile F) z‖ ≤ D * C :=
  by choose D hD hD' using compact_jet_bound isOpen_univ contDiff_profilePoint.contDiffOn hK K.subset_univ m
     constructor
     constructor
     swap
     intro z hz ht C hC
     exact (comp_jet_bound_at contDiff_profilePoint.contDiffAt
       (hF.contDiffAt_open profilePast_isOpen ⟨ht, trivial⟩) hC fun i h h' ↦ (hD' z hz i h').trans $ by bound).trans_eq $ mul_right_comm ..
     positivity
structure PhysicalApproach (l : Filter SpaceTime) (h lo hi : ℝ) where
  carrier : Set SpaceTime
  compact : IsCompact carrier
  in_carrier : ∀ᶠ z in l, z ∈ carrier
  past : ∀ᶠ z in l, z.1 < 1
  radial : ∀ᶠ z in l, (cartesianChart h z).2.1 ∈ Icc lo hi
  scale : Tendsto (fun z ↦ (cartesianChart h z).1) l $ 𝓝 0
section
variable (A : PhysicalApproach l h lo hi)
include A
theorem PhysicalApproach.positive_small (hh : 0 < h) (hh1 : h < 1 / 2) :
    ∀ᶠ z in l, 0 < (cartesianChart h z).1 ∧ (cartesianChart h z).1 ≤ 1 :=
  (A.past.mono fun _ h ↦ physicalChart_positive hh hh1 h).and $ A.scale.eventually_le_const one_pos
theorem PhysicalApproach.inPast : ∀ᶠ z in l, z ∈ BaseResidual.past := by simpa [BaseResidual.past] using A.past
end
def potentialFromScalars (H K : SpaceTime → ℝ) z :=
  (-(1 / 2 : ℝ) * z.2 1 * H z) • coordinateVector 0 +
    ((1 / 2 : ℝ) * z.2 0 * H z) • coordinateVector 1 + K z • coordinateVector 2
theorem potentialFromScalars_smooth {U} (hH : SmOn H U) (hK : SmOn K U) :
    SmOn (potentialFromScalars H K) U := by
  unfold potentialFromScalars SmOn
  fun_prop
theorem potential_eq_scalars H K :
    potential H K =
      potentialFromScalars (fun z ↦ H $ profilePoint z.1 z.2)
        (fun z ↦ K $ profilePoint z.1 z.2) := by
  unfold potential potentialFromScalars
  ring_nf
theorem potentialFromScalars_rate (hU : IsOpen U) (hlU : ∀ᶠ z in l, z ∈ U) (hq : ∀ᶠ z in l, 0 < q z ∧ q z ≤ 1) (A : PhysicalApproach l h lo hi) (hH : SmOn H U) (hK : SmOn K U) (hrH : FiniteJetRate l q H M r) (hrK : FiniteJetRate l q K M r) :
    FiniteJetRate l q (potentialFromScalars H K) M r := by
  have hV : Sm (potentialFromScalars 1 0) := by
    unfold potentialFromScalars Sm
    simp
    fun_prop
  convert finiteRate_add (add_zero r ▸ finiteRate_bilinear hrH (finiteRate_compact hV A.compact A.in_carrier M) hU hlU hq hH hV.contDiffOn $ lsmul ℝ ℝ) (finiteRate_linear hrK hU hlU hK (.toSpanSingleton ℝ $ coordinateVector 2)) hU hlU (hH.smul hV.contDiffOn) $ hK.smul contDiffOn_const using 2
  simp [potentialFromScalars]
  module
section
variable (J h C d)
def prefixPotential :=
  potentialFromScalars (cartesianUncutPrefix h (-A h) (bundleComponent C d 0) J)
    (cartesianUncutPrefix h (1 / 2 - A h) (bundleComponent C d 1) J)
def prefixVelocity :=
  spatialCurl $ prefixPotential J h C d
end
theorem liftProfile_smooth (hF : SmOn F profilePast) :
    SmOn (liftProfile F) past :=
  hF.comp contDiff_profilePoint.contDiffOn fun _ ↦ id
section
variable {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
include hh hh1
theorem cartesian_prefix_finiteJetRate {f : ℕ → Inner → ℝ}
    (A : PhysicalApproach l h lo hi)
 (hf : ∀ j, Sm $ f j) (b)
    (ha : AdmissibleScales h f (innerBox lo hi) a)
    (J M) (hM : M ≤ J + 3) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ cartesianProfile a h b f z - cartesianUncutPrefix h b f J z)
      M (h * (J + 1) + b - 2 * M) := by
  choose δ C hdelta hC hb using powered_fixed_prefix_bound hh hh1 hf lo hi b ha J M hM
  intro m hm
  choose D hD hDb using profile_jet_bound ((physicalProfile_smoothOn ha.strictMono hh hh1 hf b).sub fun p hp ↦ (physicalUncutPrefix_smoothAt hh hh1 hf b J hp.1).contDiffWithinAt) A.compact m
  use D * C, by positivity
  filter_upwards [A.in_carrier, A.past, A.radial, A.scale.eventually_lt_const hdelta] with z hz ht hX hsmall
  exact mul_assoc D .. ▸ hDb z hz ht _ fun i hi ↦ hb i (by omega) _ ht hsmall hX
theorem cartesianUncutPrefix_smooth {d} (hd : SmoothCoefficients d) C J b i :
    SmOn (cartesianUncutPrefix h b (bundleComponent C d i) J) past :=
  liftProfile_smooth fun _ hp ↦ (physicalUncutPrefix_smoothAt hh hh1 (bundleComponent_smooth hd C i) b J hp.1).contDiffWithinAt
open Finset in
theorem finset_monomial_rate
    (A : PhysicalApproach l h lo hi) (hU : IsOpen U) (hKU : innerBox lo hi ⊆ U)
    s (f : ι → Inner → ℝ) (b : ι → ℝ) bmin
    (hf : ∀ i ∈ s, SmOn (f i) U) (hmin : ∀ i ∈ s, bmin ≤ b i) (M) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ ∑ i ∈ s, cartesianMonomial h (b i) (f i) z) M $ bmin - M := by
  intro m hm
  choose K hK hKi hLU using exists_compact_between (innerBox_isCompact lo hi) hU hKU
  have term i his :
      JetRate l _ (cartesianMonomial h (b i) $ f i) m (bmin - M) := open PhysicalCoordinateBounds JetBounds ModulatedHistories in by
    choose F hF hFf using spec_smooth_extension hK hU hLU $ hf i his
    choose B hB hBb using (physical_homogeneous_derivative_bound (mul_pos two_pos hh) (b := b i)
      (by linarith) lo hi ·
      ((powerLift_contDiffOn $ b i).mul $ hF.comp_contDiffOn $
        xLift_contDiffOn.prodMk $ etaLift_contDiffOn $ 2 * h)
      (by simp_all [-dilation_apply, powerLift_homogeneous, xLift_homogeneous, etaLift_homogeneous, mul_assoc]))
    choose E hE hEb using finite_prefix_ub B 0 m
    choose D hD hDb using profile_jet_bound (fun p hp ↦ (pullback_smoothAt hh hh1 hp.1 hF.contDiffAt).contDiffWithinAt) A.compact m
    refine JetRate.congr_on ⟨D * E, by positivity, ?_⟩ ((isOpen_physicalDomain hh hh1 isOpen_interior).preimage (contDiff_profilePoint (n := 0)).continuous) (by filter_upwards [A.past, A.radial] with z ht hX using ⟨ht, hKi $ physicalChart_inner_mem hh hh1 ht hX⟩) fun z hz ↦ congrArg (_ * ·) (hFf $ interior_subset hz.2)
    filter_upwards [A.in_carrier, A.past, A.radial, A.positive_small hh hh1] with z hz ht hX ⟨hq0, hq1⟩
    rw [mul_assoc]
    exact hDb z hz ht _ fun k hk ↦ (hBb k _ ht hq1 hX).trans $ mul_le_mul (hEb k hk) (rpow_le_rpow_of_exponent_ge hq0 hq1 $ sub_le_sub (hmin i his) $ mod_cast hk.trans hm) (by positivity) hE
  choose! C hC hCb using term
  use ∑ i ∈ s, C i, sum_nonneg hC
  filter_upwards [s.eventually_all.2 hCb, A.past, A.radial] with z hz ht hX
  grw [iteratedFDeriv_fun_sum_apply, norm_sum_le, sum_mul]
  exact sum_le_sum hz
  exact fun i hj ↦ contDiffAt_infty.1 ((pullback_smoothAt hh hh1 ht $ (hf i hj).contDiffAt_open hU $ hKU $ physicalChart_inner_mem hh hh1 ht hX).comp z
      contDiff_profilePoint.contDiffAt) m
end
section
variable {l d a}
theorem prefixVelocity_smooth (hh : 0 < h) (hh1 : h < 1 / 2)
 (hd : SmoothCoefficients d) (J) (C) :
    SmOn (prefixVelocity J h C d) past :=
  let hs := cartesianUncutPrefix_smooth hh hh1 hd C J
  contDiffOn_spatialCurl (potentialFromScalars_smooth (hs _ 0) $ hs _ 1) le_rfl
theorem velocity_prefix_rate
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
 (hd : SmoothCoefficients d)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox lo hi) a)
    J M (hM : M + 1 ≤ J + 3) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1)
      (fun z ↦ baseVelocity a h C d z - prefixVelocity J h C d z)
      M (h * (J + 1) - CoordinateAlgebra.A h - 2 * (M + 1)) := by
  have hP i {b} := physicalProfile_smoothOn ha.strictMono hh hh1 (bundleComponent_smooth hd C i) b
  rcases cartesianUncutPrefix_smooth hh hh1 hd C J with hpref
  rcases A.positive_small hh hh1 with hq
  have hc i b := cartesian_prefix_finiteJetRate hh hh1 A (bundleComponent_smooth hd C i) b (admissible_component hd ha i) J _ hM
  exact finiteRate_congr_on (fun j hj ↦ JetRate.spatialCurl (by
    convert (potentialFromScalars_rate past_isOpen A.inPast hq A ((liftProfile_smooth (hP 0)).sub $ hpref _ 0) ((liftProfile_smooth (hP 1)).sub $ hpref _ 1) (hc 0 (-CoordinateAlgebra.A h)) (finiteRate_weaken (hc 1 (1 / 2 - CoordinateAlgebra.A h)) hq $ by linarith)) (j + 1) (by omega) using 1
    ext
    simp [potentialFromScalars, potential, liftProfile]
    ring
    push_cast; ring) past_isOpen A.inPast $ (contDiffOn_potential (hP 0) $ hP 1).sub $ potentialFromScalars_smooth (hpref _ 0) $ hpref _ 1) past_isOpen A.inPast fun z hz ↦ spatialCurl_sub ((contDiffOn_potential (hP 0) $ hP 1).contDiffAt_open past_isOpen hz).diffAt ((potentialFromScalars_smooth (hpref _ 0) $ hpref _ 1).contDiffAt_open past_isOpen hz).diffAt
end
theorem prefixVelocity_growth {l d h hi lo C}
    (hh : 0 < h) (hh1 : h < 1 / 2) (A : PhysicalApproach l h lo hi)
 (hd : SmoothCoefficients d) (J M) :
    FiniteJetRate l (fun z ↦ (cartesianChart h z).1) (prefixVelocity J h C d)
      M (-CoordinateAlgebra.A h - (M + 1)) := by
  rcases A.positive_small hh hh1 with hq
  have growth i b :=
    finiteRate_congr_on (finset_monomial_rate hh hh1 A isOpen_univ le_top _ _ _ b (fun j _ ↦ (bundleComponent_smooth hd C i j).contDiffOn) (fun i _ ↦ by
        unfold slowOrder
        bound) $ M + 1) past_isOpen A.inPast fun z hz ↦ .symm $ physicalUncutPrefix_eq_finiteProfile hh hh1 b _ J hz.1
  rcases cartesianUncutPrefix_smooth hh hh1 hd C J with hc
  rw [prefixVelocity, prefixPotential]
  exact fun j hj ↦ (potentialFromScalars_rate past_isOpen A.inPast hq A (hc _ 0) (hc _ 1) (mod_cast growth 0 _) (finiteRate_weaken (growth 1 _) hq $ by simp) _ $ by omega).spatialCurl past_isOpen A.inPast $ potentialFromScalars_smooth (hc _ 0) $ hc _ 1
def profileDerivative (F : Chart → ℝ) p :=
  rDeriv F p (0, (1, 0))
theorem profileDerivative_smooth (hF : SmOn F profilePast) : SmOn (profileDerivative F) profilePast :=
  (hF.fderiv_of_isOpen profilePast_isOpen le_rfl).clm_apply contDiffOn_const
def annularPast : Set SpaceTime :=
  {z | z.1 < 1 ∧ 0 < radialEnergy z.2}
theorem annularPast_isOpen : IsOpen annularPast :=
  isOpen_Iio.prod $ isOpen_lt continuous_const (contDiff_radialEnergy (n := 0)).continuous
theorem annularPast_subset : annularPast ⊆ past := fun _ hz ↦ ⟨hz.1, trivial⟩
variable (c : ℝ)
def radialPower (z : SpaceTime) :=
  (2 * radialEnergy z.2) ^ c
theorem radialPower_smooth : SmOn (radialPower c) annularPast :=
  .rpow_const_of_ne (by fun_prop [radialEnergy]) fun _ hz ↦ mul_ne_zero two_ne_zero hz.2.ne'
def stressForce (theta axial : Chart → ℝ) (z : SpaceTime) :=
  tangentialStressForce theta axial z.1 z.2
theorem stressForce_eq_scalars (hs : 0 < radialEnergy z.2) :
    stressForce theta axial z =
      potentialFromScalars (fun z ↦ -2 * (liftProfile (profileDerivative theta) z +
        2 * radialPower (-1) z * liftProfile theta z)) (fun z ↦
        -(radialPower (1 / 2) z * liftProfile (profileDerivative axial) z +
          radialPower (-(1 / 2)) z * liftProfile axial z)) z := by
  rcases mul_nonneg zero_le_two hs.le with h0
  unfold stressForce tangentialStressForce radialDivergence potentialFromScalars radialPower profileDerivative liftProfile partialS pack profilePoint
  simp only [rpow_neg h0, rpow_one, ← sqrt_eq_rpow]
  field_simp
  rw [sq_sqrt h0]
  ring_nf
theorem stressForce_smooth (ht : SmOn theta profilePast) (ha : SmOn axial profilePast) (hr : 0 < r) (h0 : ∀ {z : SpaceTime}, z.1 < 1 → (cartesianChart h z).2.1 < r → stressForce theta axial =ᶠ[𝓝 z] 0) :
    SmOn (stressForce theta axial) past := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  rcases (radialEnergy_nonneg z.2).eq_or_lt' with hs | hs
  · exact contDiffAt_const.congr_of_eventuallyEq $ h0 hz.1 $ by
      change radialEnergy z.2 / _ < r
      simp_all
  have := radialPower_smooth
  have := fun F hF ↦ (@liftProfile_smooth F hF).mono annularPast_subset
  have := profileDerivative_smooth ht
  have := profileDerivative_smooth ha
  apply (ContDiffOn.congr _ fun z hz ↦ stressForce_eq_scalars hz.2).contDiffAt_open annularPast_isOpen ⟨hz.1, hs⟩
  unfold potentialFromScalars
  fun_prop
def baseStressForce (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) : VelocityField :=
  stressForce (baseStressTheta a h C d) $ baseStressAxial a h C d
def chartedDomain (h : ℝ) (U : Set Inner) :=
  {z | z.1 < 1 ∧ (cartesianChart h z).2 ∈ U}
theorem chartedDomain_isOpen (hh : 0 < h) (hh1 : h < 1 / 2)
    {U} (hU : IsOpen U) : IsOpen $ chartedDomain h U :=
  (isOpen_physicalDomain hh hh1 hU).preimage contDiff_profilePoint.continuous_zero
def baseResidual (a : ℕ → ℕ) (h C : ℝ) (d : Coefficients) (z : SpaceTime) :=
  navierStokesResidual (baseVelocity a h C d) (basePressure a h C d) z.1 z.2 -
    baseStressForce a h C d z
def stressPair (d : Coefficients) (j : ℕ) (w : Inner) : Inner :=
  (d.stressTheta j w, d.stressAxial j w)
theorem stressPair_smooth {d} (hd : SmoothCoefficients d) (j) :
    Sm $ stressPair d j := by cases hd; apply_rules [ContDiff.prodMk]
def higherStressQuotient (d : Coefficients) (zeta : Inner → ℝ)
    j w :=
  if j ≤ 1 then 0 else (zeta w)⁻¹ • stressPair d j w
def activeWindow (a b : ℝ) : Set Inner :=
  Ioo (exp a) (exp b) ×ˢ uIcc1
def activeZeta c a b (w : Inner) := radialWeight c a b w.1
def activeDelta a b (w : Inner) := edgeDistance a b $ log w.1
def StressZeroCore (d : Coefficients) r :=
  ∀ j, ∀ X ∈ Ico 0 r, ∀ eta ∈ uIcc1,
    d.stressTheta j (X, eta) = 0 ∧ d.stressAxial j (X, eta) = 0
theorem physicalProfile_zero_of_all a h b {f : ℕ → Inner → V} {p}
    (hf : ∀ j, f j (physicalChart h p).2 = 0) : physicalProfile a h b f p = 0 := by
  simp_all [physicalProfile, slowSum_eq_leading_of_positive_zero]
theorem stressForce_zero_of_profile_germs {theta axial z}
    (h : ∀ᶠ p in 𝓝 (profilePoint z.1 z.2), theta p = 0 ∧ axial p = 0) :
    stressForce theta axial z = 0 := by
  have := eventually_and.1 h
  simp [stressForce, tangentialStressForce, radialDivergence, SimilarityProfile.partialS,
    EventuallyEq.fderiv_eq this.1, EventuallyEq.fderiv_eq this.2, h.self_of_nhds, pack]

variable {h C : ℝ}
theorem stressForce_core_germ_of (hh : 0 < h) (hh1 : h < 1 / 2) {d} {z : SpaceTime} (P : (ℕ → Inner → ℝ) → Chart → ℝ)
    (hzero : ∀ {g : ℕ → Inner → ℝ} {p : Chart}, (∀ j, g j (physicalChart h p).2 = 0) → P g p = 0)
    (hc : StressZeroCore d r) (ht : z.1 < 1) (hX : (cartesianChart h z).2.1 < r) :
    stressForce (P $ bundleComponent C d 3) (P $ bundleComponent C d 4) =ᶠ[𝓝 z] 0 := by
  filter_upwards [(chartedDomain_isOpen hh hh1 $ isOpen_lt continuous_fst continuous_const).mem_nhds ⟨ht, hX⟩] with y ⟨ht, hX⟩
  rcases (radialEnergy_nonneg y.2).eq_or_lt' with hs | hs
  unfold stressForce tangentialStressForce radialDivergence profilePoint pack
  simp_all
  apply stressForce_zero_of_profile_germs
  filter_upwards [(isOpen_physicalDomain hh hh1 $ isOpen_Ioo.preimage continuous_fst).mem_nhds ⟨ht, inner_X_pos hh hh1 ht hs, hX⟩] with p ⟨h1, h2⟩
  exact (forall_and.1 fun j ↦ hc j _ (Ioo_subset_Ico_self h2) _ (physicalChart_inner_mem hh hh1 h1 $ Ioo_subset_Icc_self h2).2).imp hzero hzero
theorem baseStressForce_smooth_past {d} (ha : StrictMono a)
    (hh : 0 < h) (hh1 : h < 1 / 2) (hr : 0 < r)
    (hd : SmoothCoefficients d) (hc : StressZeroCore d r) :
    SmOn (baseStressForce a h C d) past := by
  refine stressForce_smooth ?_ ?_ hr $ stressForce_core_germ_of hh hh1 _ (physicalProfile_zero_of_all a h _) hc <;> apply physicalProfile_smoothOn ha hh hh1 $ bundleComponent_smooth hd C _
end BaseResidual
-- === NavierStokes.BaseExterior ===
open BaseResidual
namespace BaseExterior
open SimilarityProfile PhysicalHeatCoordinates
open TerminalStress hiding PhysicalProfile
open AxisymmetricFields hiding partialS partialZ velocity
variable {p : PhysicalPoint}
section
variable (C h)
def heatCoefficient : PhysicalProfile :=
  swirlCoefficient C h fun _ ↦ 1
def heatPressure : PhysicalProfile :=
  canonicalPressure $ heatCoefficient C h
end
variable (h R) in
def exteriorDomain : Set PhysicalPoint :=
  {p | p.1 < 1 ∧ R < (physicalChart h p).2.1}
theorem _root_.NavierStokes.AxisymmetricFields.radial_slice_hasDerivAt
    {K} {p} (hK : DfAt K p) :
    HasDerivAt (fun s ↦ K (p.1, (s, p.2.2))) (AxisymmetricFields.partialS K p) p.2.1 :=
  hK.hasFDerivAt.comp_hasDerivAt _ $ (hasDerivAt_const ..).prodMk $ (hasDerivAt_id _).prodMk $ hasDerivAt_const ..
section
variable {F} (W : NominalProfile.Witness F)
def nominalHeatSwitch := OutgoingDilation.switchRadius F W.radius
def nominalExteriorRadius :=
  max (nominalOuterX W) $ max W.radius $ nominalHeatSwitch W * exp 3
def nominalHeatNormalization :=
  normalization F.data $ nominalHeatSwitch W
theorem nominalExteriorRadius_pos : 0 < nominalExteriorRadius W :=
  (nominalOuterX_pos W).trans_le $ le_max_left _ _
end
end BaseExterior

-- === NavierStokes.ConstructedSlowBase ===
namespace ConstructedSlowBase
open BaseExterior NominalProfile OutgoingProfile
open AxisSourceRegularity (Z2_smooth Z_smooth omegaDivX omegaDivX_smooth partialX_axisFactor Z2_axisFactor omega_axisFactor Z_axisFactor axisFactor)
variable {F : Profile} {K : Set Inner} {h : ℝ} {a : ℕ → ℕ}
theorem admissibleScales_mono {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℕ → Inner → V} {K'} (ha : AdmissibleScales h f K a) (hK : K' ⊆ K) : AdmissibleScales h f K' a where
  positive := ha.1
  __ := ha
  ordinary := by
    cases ha
    grind
  blown := by
    cases ha
    grind
section
variable {S C rho inner U base} {s : Scheme S h C} {A : SlowRecursion.LocalHierarchy rho U h C base} (L : Localization s A inner) (B0 : BaseAgreement s A inner) (Z0 : ZeroOrderSolved s inner) (hI : uIcc1 ⊆ S)
open SimilarityProfile (InnerProfile partialX Z pullback q_pos partialX_smoothAt pullback_smoothAt)
open DiagonalResidual SlowResidualMatching ContinuousLinearMap Finset ResidualRegularity ResidualStability AxisymmetricFields CoordinateAlgebra ProfileHistories
set_option maxHeartbeats 400000 in
theorem repaired_jetRate {l} {hi : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (P : PhysicalApproach l h 0 hi)
    (ha : AdmissibleScales h (coefficientBundle C $ coefficients L B0 Z0 hI) (innerBox 0 hi) a)
    (hbase : s.base.beta = betaFromU s.domain 0 s.base.axial)
    (hp : ∀ n (w : Inner), 0 < w.1 → |w.2| ≤ 1 → pressureCoefficient h C (asSlowProfiles s) n w = 0)
    m {n} (hn : 0 ≤ n) :
    JetRate l (fun z ↦ (cartesianChart h z).1)
      (baseResidual a h C $ coefficients L B0 Z0 hI) m n := by
  rcases coefficients_smooth L B0 Z0 hI with hd
  set d := coefficients L B0 Z0 hI
  rcases bundleComponent_smooth hd C with hB
  have havg {n w} := (congrFun ((congrArg partialX $ funext fun _ ↦ (primitive_eq_mul_average ..).symm).trans $ partialX_primitive $ hd.axial n) w).symm.trans $ partialX_axisFactor (hB 0 n).contDiffAt.diffAt
  have hr : 0 < inner / 8 := by linarith [L.inner_pos]
  have hc : StressZeroCore d _ := fun n X hX eta _ ↦ by
    constructor
    all_goals exact extendCoreZero_zero_left _ L.inner_pos _ hX.2.le
  set O := {w : Inner | CoordinateAlgebra.L h w.2 ≠ 0 ∧ |w.2| < (commonWindow s hI).inner}
  have hO : IsOpen O := (isOpen_ne_fun (by
      unfold CoordinateAlgebra.L
      fun_prop) continuous_const).inter $ isOpen_lt continuous_snd.abs continuous_const
  rcases (commonWindow s hI).one_lt_inner with hw1
  have hKO : innerBox 0 hi ⊆ O := fun w hw ↦
    have := abs_le.2 hw.2
    ⟨(L_pos hh.le hh1 $ by simp [this]).ne', this.trans_lt hw1⟩
  let phi := (extendedCoefficient s hI · 0)
  let u := (extendedCoefficient s hI · 1)
  let beta := (extendedCoefficient s hI · 2)
  have hE n i {x} := (extendedCoefficient_contDiff s hI n i).contDiffAt (x := x)
  set f := asSlowProfiles s
  have : CoordinateAlgebra.A h = 1 / 2 + h := rfl
  choose J hJ hgain using ((eventually_ge_atTop m).and $ (tendsto_natCast_atTop_atTop.const_mul_atTop hh).eventually_ge_atTop $ n + 7 * m + 17).exists
  let F i := physicalUncutPrefix h (angularExponent h) (bundleComponent C d i) J
  let win := {w : Inner | 0 < w.1 ∧ |w.2| ≤ 1}
  have ex n i ⦃w⦄ (hw : w ∈ win) := extendedCoefficient_eq s hI n i hw.1.le hw.2
  have hin p ht hs : SimilarityProfile.inner h p ∈ win := ⟨inner_X_pos hh hh1 ht hs, abs_le.2 $ Ioo_subset_Icc_self $ TerminalHistoryBridge.eta_mem_interior hh hh1 ht⟩
  rcases P.positive_small hh hh1 with hq
  rcases ha.strictMono with hsm
  rcases baseVelocity_smooth hsm hh hh1 hd C with hus
  have hps : SmOn (basePressure a h C d) past :=
    liftProfile_smooth $ physicalProfile_smoothOn hsm hh hh1 (hB 2) _
  rcases prefixVelocity_smooth hh hh1 hd J C with huJs
  rcases cartesianUncutPrefix_smooth hh hh1 hd C J (pressureExponent h) 2 with hpJs
  have hJ0 {z} := stressForce_core_germ_of hh hh1 (C := C) (z := z) (physicalUncutPrefix h (angularExponent h) · J) (by simp_all [physicalUncutPrefix, uncutPrefix_eq_sum, powerCoefficient]) hc
  have htJ := stressForce_smooth ?_ ?_ hr hJ0
  any_goals exact fun _ hp ↦ (physicalUncutPrefix_smoothAt hh hh1 (hB _) _ J hp.1).contDiffWithinAt
  rcases contDiffOn_residual past_isOpen huJs hpJs with hR0
  rcases hR0.sub htJ with hEJs
  rcases (contDiffOn_residual past_isOpen (huJs.add $ hus.sub huJs)
      $ hpJs.add $ hps.sub hpJs).sub hR0 with hDfs
  convert (JetRate.add _ (residualDifference_jetRate past_isOpen P.inPast hq huJs (hus.sub huJs) hpJs (hps.sub hpJs)
      m (b := m + 3) _ hn (finiteRate_weaken (prefixVelocity_growth hh hh1 P hd J _) hq _) (finiteRate_weaken (velocity_prefix_rate hh hh1 P hd ha J _ _) hq _) $ finiteRate_weaken (cartesian_prefix_finiteJetRate hh hh1 P (hB 2) _ (admissible_component hd ha 2) J _ _) hq _) past_isOpen P.inPast hEJs hDfs).add (by
      have stress l' (A : PhysicalApproach l' h _ hi) : JetRate l' _ (stressForce (F 3) (F 4) - baseStressForce a h C d) m n := by
        rcases admissibleScales_mono ha $ prod_mono_left $ Icc_subset_Icc_left hr.le with ha
        let c := angularExponent h
        have hF i := (physicalProfile_smoothOn hsm hh hh1 (hB i) c).sub fun _ hp ↦ (physicalUncutPrefix_smoothAt hh hh1 (hB i) c J hp.1).contDiffWithinAt
        rcases A.positive_small hh hh1 with hq
        have hlU : ∀ᶠ z in l', z ∈ annularPast := by
          filter_upwards [A.past, A.radial] with z ht hX using ⟨ht, lt_of_lt_of_eq (mul_pos (physicalChart_positive hh hh1 ht) $ hr.trans_le hX.1) $ q_mul_X hh hh1 ht⟩
        have hv i := (cartesian_prefix_finiteJetRate hh hh1 A (hB i) c (admissible_component hd ha i) J (m + 1) $ by omega).truncate m
        have hdr i : FiniteJetRate l' _ (liftProfile _) m _ := by
          choose δ K hdelta hK hb using powered_fixed_prefix_bound hh hh1 (hB i) _ hi c (admissible_component hd ha i) J (m + 1) $ by omega
          intro k hk
          choose D hD hDb using profile_jet_bound (profileDerivative_smooth $ hF i) A.compact k
          use D * K, by positivity
          filter_upwards [A.in_carrier, A.past, A.radial, A.scale.eventually_lt_const hdelta] with z hz ht hX hsmall
          exact mul_assoc D K _ ▸ hDb z hz ht _ fun j hj ↦ le_trans (norm_iteratedFDeriv_clm_apply_const (((hF i).fderiv_of_isOpen profilePast_isOpen le_rfl).contDiffAt_open profilePast_isOpen ⟨ht, trivial⟩) $ nat_le_infty j) $ Eq.trans_le (by simp [norm_iteratedFDeriv_fderiv]) $ hb (j + 1) (by omega) _ ht hsmall hX
        have rp k (hk : -1 ≤ k := by norm_num) : FiniteJetRate l' _ (radialPower k) m _ :=
          finiteRate_congr_on (finset_monomial_rate hh hh1 A (isOpen_lt continuous_const continuous_fst) (fun w hw ↦ hr.trans_le hw.1.1) {0} (fun _ w ↦ (2 * w.1) ^ k) _ _ (by
            intros
            unfold SmOn
            fun_prop (disch := grind)) (fun _ _ ↦ hk) m) annularPast_isOpen hlU fun z hz ↦ by
          simp [cartesianMonomial, pullback]
          rw [← mul_rpow (q_pos hh hh1 hz.1).le $ mul_nonneg zero_le_two (inner_X_pos hh hh1 hz.1 hz.2).le, mul_left_comm, q_mul_X hh hh1 hz.1]
          rfl
        have hl i := (liftProfile_smooth $ hF i).mono annularPast_subset
        have hd' i := (liftProfile_smooth $ profileDerivative_smooth $ hF i).mono annularPast_subset
        have := radialPower_smooth
        apply ((finiteRate_congr_on (potentialFromScalars_rate annularPast_isOpen hlU hq A _ _ (finiteRate_linear (finiteRate_add (finiteRate_weaken (hdr 3) hq $ by grind) (finiteRate_bilinear (rp $ -1) (hv 3) annularPast_isOpen hlU hq _ _ $ 2 • mul ℝ ℝ) annularPast_isOpen hlU _ _) annularPast_isOpen hlU _ $ lsmul ℝ ℝ 2) $ finiteRate_add (finiteRate_bilinear (rp 2⁻¹) (hdr 4) annularPast_isOpen hlU hq _ _ $ mul ℝ ℝ) (finiteRate_bilinear (rp (-2⁻¹)) (hv 4) annularPast_isOpen hlU hq _ _ $ mul ℝ ℝ) annularPast_isOpen hlU _ _) annularPast_isOpen hlU fun z hz ↦ _) m le_rfl).weaken hq $ by grind [angularExponent]
        all_goals try
          clear hus huJs hps
          unfold SmOn liftProfile at *
          fun_prop
        simp +zetaDelta [baseStressForce, baseStressTheta, baseStressAxial, angularExponent, stressForce_eq_scalars hz.2, potentialFromScalars, liftProfile, BaseResidual.profileDerivative, cartesianProfile, cartesianUncutPrefix, fderiv_fun_sub (physicalProfile_smoothAt hsm hh hh1 (hB _) _ (p := profilePoint z.1 z.2) hz.1).diffAt (physicalUncutPrefix_smoothAt hh hh1 (hB _) _ J hz.1).diffAt]
        module
      choose K hK hb using stress _ ⟨_, P.compact, mem_inf_of_left P.in_carrier, mem_inf_of_left P.past, eventually_inf_principal.2 $ P.radial.mono fun z hz hzs ↦ ⟨le_of_not_gt hzs, hz.2⟩, tendsto_inf_left P.scale⟩
      use K, hK
      filter_upwards [P.past, hq, eventually_inf_principal.mp hb] with z ht ⟨hqz, _⟩ hbz
      apply (em _).elim (fun hs ↦ _) hbz
      erw [(((hJ0 ht hs).sub $ stressForce_core_germ_of hh hh1 _ (physicalProfile_zero_of_all a h _) hc ht hs).iteratedFDeriv ℝ m).self_of_nhds]
      simp
      positivity

      ) past_isOpen P.inPast
    (hEJs.add hDfs) (htJ.sub $ baseStressForce_smooth_past hsm hh hh1 hr hd hc) using 2
  simp [residualDifference, baseResidual]
  open SimilarityProfile SlowDivergence SlowStressSupport in
  rcases chartedDomain_isOpen hh hh1 hO with hW
  have hlW : ∀ᶠ z in l, z ∈ chartedDomain h O := by
    filter_upwards [P.past, P.radial] with z ht hX using ⟨ht, hKO $ physicalChart_inner_mem hh hh1 ht hX⟩
  have key {ι} t (g : ι → _) c (hs : ∀ i, SmOn (g i) O) hc :
      SmOn _ (chartedDomain h O) ∧ FiniteJetRate l _ _ m (h * J - m) :=
    ⟨.sum (s := t) fun i _ z hz ↦ (show SmAt (cartesianMonomial h (c i) _) z from
      (pullback_smoothAt hh hh1 hz.1 $ (hs i).contDiffAt_open hO hz.2).comp z
        contDiff_profilePoint.contDiffAt).contDiffWithinAt,
      finset_monomial_rate hh hh1 P hO hKO t g c _ (fun i _ ↦ hs i) hc m⟩
  let regularTransportTerm e α (g : ℕ → InnerProfile) : TailIndex → InnerProfile
    | none => -Z2 h (e + slowOrder h J) (g J)
    | some (i, j) => fun w ↦ beta i w * (w.1 * partialX (g j) w + α * g j w) +
        u i w * Z h (e + slowOrder h j) (g j) w
  let regularPressureTerm : PressureIndex → InnerProfile
    | .inl i => regularTransportTerm (-1) 2⁻¹ beta i / 2
    | .inr none => omegaDivX h u beta J / 2
    | .inr (some ij) => fun w ↦ -C⁻¹ ^ 2 * (phi ij.1 w * phi ij.2 w)
  have rt {e α k} i : SmOn (regularTransportTerm e α (extendedCoefficient s hI · k) i) O := fun w hw ↦ by
    apply ContDiffAt.contDiffWithinAt
    cases i
    exacts [(Z2_smooth h _ (hE J k) hw.1).neg, ((hE _ 2).mul $ (contDiffAt_fst.mul $ partialX_smoothAt (hE _ k) le_rfl).add $ contDiffAt_const.mul (hE _ k)).add $ (hE _ 1).mul $ Z_smooth h _ (hE _ k) hw.1]
  choose hR hr using key (pressureIndices J) regularPressureTerm (pressurePower J h · - 1) (by
    rintro (i | _ | ij)
    exacts [(rt i).div_const 2, fun w hw ↦ ((omegaDivX_smooth h _ _ J w (hE · 1) (hE · 2) hw.1).div_const 2).contDiffWithinAt, fun w _ ↦ (contDiffAt_const.mul $ (hE _ 0).mul (hE _ 0)).contDiffWithinAt]) fun i hi ↦ by
    rcases i with _ | _ | _
    all_goals simp [pressureIndices] at hi
    all_goals grind [transportPower_lower hh J 0 hi, transportPower, pressurePower, SlowExpansionResidual.pressureExponent, slowOrder]
  choose hF ha using key _ (regularTransportTerm _ _ phi) _ rt fun _ hi ↦ (transportPower_lower hh J (angularExponent h) hi).trans' $ by grind [angularExponent, slowOrder]
  choose hZ hx using key _ (regularTransportTerm _ _ u) _ rt fun _ hi ↦ (transportPower_lower hh J (axialExponent h) hi).trans' $ by grind [axialExponent, slowOrder]
  have hrv : ContDiff ℝ ∞ fun z : SpaceTime ↦ z.2 0 • coordinateVector 0 + z.2 1 • coordinateVector 1 := by fun_prop
  rcases finiteRate_bilinear hr (finiteRate_compact hrv P.compact P.in_carrier m) hW hlW hq hR hrv.contDiffOn $ lsmul ℝ ℝ with hr
  rw [add_zero] at hr
  rcases hR.smul hrv.contDiffOn with e1
  rcases hF.const_smul $ 2 / C with hH
  rcases potentialFromScalars_smooth hH hZ with e2
  refine ((finiteRate_congr_on (finiteRate_add hr (potentialFromScalars_rate hW hlW hq P hH hZ (finiteRate_linear ha hW hlW hF $ lsmul ℝ ℝ _) hx) hW hlW e1 e2) hW hlW
    (.of_subset_closure (fun z hz ↦ ?_) (e1.add e2).continuousOn (hEJs.mono fun _ hz ↦ ⟨hz.1, trivial⟩).continuousOn inter_subset_left $ Dense.open_subset_closure_inter ((dense_compl_singleton 0).preimage $ (PiLp.isOpenMap_apply 2 _ 0).comp isOpenMap_snd) hW)) m le_rfl).weaken hq ?_
  rcases hz with ⟨⟨hzt, hzO⟩, hs⟩
  replace hs : 0 < radialEnergy z.2 := by
    simp_all [radialEnergy]
    positivity
  let p := profilePoint z.1 z.2
  rcases hin p hzt hs with ⟨hX, hw⟩
  have hpg {b f g} (he : ∀ n, EqOn (f n) (g n) win) : GermEq p (physicalUncutPrefix h b f J) $ finiteProfile J h b g := by
    filter_upwards [prod_mem_nhds (Iio_mem_nhds hzt) $ continuousAt_fst.preimage_mem_nhds $ Ioi_mem_nhds hs] with y ⟨hyt, hys⟩
    simp [physicalUncutPrefix_eq_finiteProfile hh hh1 b f J hyt, finiteProfile, pullback, (he · $ hin _ hyt hys)]
  rcases hI $ abs_le.1 hw with heta
  rcases s.domain.isOpen with hS
  have hx {g} := (xProfile_contDiffAt hS g hX heta).of_le $ nat_le_infty 2
  rw [residual_congr, navierStokesResidual_slowVelocity hh hh1 J C f hzt hs (fun n _ ↦ contDiffAt_fst.mul hx) (fun n _ ↦ hx) (fun n _ ↦ hx) fun n _ ↦ hx.differentiableAt two_ne_zero]
  · simp only [potentialFromScalars, cartesianMonomial, pullback]
    set w := SimilarityProfile.inner h p
    have k g := (hO.inter $ isOpen_lt continuous_const continuous_fst).eventually_mem ⟨hzO, hX⟩ |>.mono fun y hy ↦ (extendEven_eq g hy.2.le hy.1.2.le).symm
    have hv j : f.flux j =ᶠ[𝓝 w] axisFactor (beta j) := (k _).mono fun y ↦ congrArg (y.1 * ·)
    have hu j : f.axial j =ᶠ[𝓝 w] u j := k _
    have hph j : f.phi j =ᶠ[𝓝 w] phi j := k _
    have tr {e α g g'} (hk : ∀ j, g j =ᶠ[𝓝 w] g' j) i : regularTransportTerm e α g' i w = transportTerm J h e α f.flux f.axial g i w := by
      cases i
      all_goals simp [transportTerm, regularTransportTerm, transportKernel, transportPair, axisFactor, Z2_congr_germ h _ $ hk J, (hv _).eq_of_nhds, (hu _).eq_of_nhds, (hk _).eq_of_nhds, (partialX_congr_germ $ hk _).eq_of_nhds, AxisSourceRegularity.Z_congr_germ h _ $ hk _]
      field_simp
    have pr i : pressureTerm J h C f i w / (2 * w.1) = regularPressureTerm i w := by
      have hb j : ContDiffAt ℝ 2 (beta j) w := (hE j 2).of_le $ nat_le_infty 2
      rcases i with (_ | _) | _ | _
      all_goals simp [pressureTerm, ← tr hv, regularTransportTerm, regularPressureTerm, (hph _).eq_of_nhds, omegaCoefficient_congr_germ (g := ofBeta u u beta u) h J (fun j _ ↦ hv j) fun j _ ↦ hu j, omegaCoefficient_eq_omega, ofBeta, omega_axisFactor h u beta J w (fun j _ ↦ hb j) hzO.1, partialX_axisFactor, Z_axisFactor, (hb _).differentiableAt two_ne_zero, axisFactor, show Z2 h _ _ w = w.1 * Z2 h _ _ w from Z2_axisFactor h _ (hb J) hzO.1]
      all_goals grind
    simp only [tr hph, tr hu, ← pr]
    rw [radialTail_eq_finite_monomials hh hh1 J C f hzt]
    simp [stressForce, tangentialStressForce, radialFluxExpansion, finiteSeries, hp _ _ hX hw]
    have ht : p.1 < 1 := hzt
    have key k {D g : ℕ → InnerProfile} c (hD : ∀ n, SlowStressSupport.Smooth S $ D n) (hg : ∀ n w, D n w = w.1 ^ (2 * k + 1) / c * g n (radiusPoint w)) {G} (e : GermEq p G $ finiteProfile J h (angularExponent h) fun n ↦ fromRadius $ stress (k + 1) $ D n) :
        radialDivergence k.succ G p =
          -(sqrt (2 * p.2.1) ^ k / c * finiteSeries J (q h p) h (angularExponent h - 1 / 2 - k / 2) (g · w)) := by
      rcases sqrt_pos.2 $ mul_pos two_pos hX with hr
      rcases q_pos hh hh1 ht with hq
      have hd n := (fromRadius_smoothAt hX $ primitive_stress_smoothAt hS (hD n) (k + 1) hr heta).diffAt
      simp only [radialDivergence, partialS, e.eq_of_nhds, e.fderiv_eq]
      change radialDivergence _ _ p = _
      erw [radialDivergence_sum fun n _ ↦ pullback_differentiableAt hh hh1 ht $ hd n, finiteSeries, mul_sum, ← sum_neg_distrib]
      congr 1 with n
      rcases primitive_stress_radial_identity hS (hD n) (k + 1) (w := (_, w.2)) hr heta with hi
      rw [radialDivergence_pullback hh hh1 _ ht $ hd n, fromRadius, partialX_fromRadius hX $ ContDiffAt.diffAt $ primitive_stress_smoothAt hS (hD n) (k + 1) hr heta]
      set r := sqrt $ 2 * w.1
      simp only [hg, show radiusPoint (r, w.2) = w from sq_half hX.le, physical_radius hh hh1 ht, rpow_add hq, rpow_sub hq, rpow_div_two_eq_sqrt _ hq.le, rpow_natCast, rpow_one] at hi ⊢
      field_simp
      linear_combination (norm := (field_simp; ring!)) √(q h p) ^ k / r ^ k * hi
    rcases key 0 (g := axialCoefficient h f) 1 (zDensity_smooth L B0 Z0) (by simp [zDensity, f]) $ hpg fun n _ hw ↦ (coefficients_stress_eq L B0 Z0 hI n hw.1.le hw.2).2 with h0
    simp at h0
    erw [key 1 C (thetaDensity_smooth L B0 Z0) (fun _ _ ↦ rfl) $ hpg fun n _ hw ↦ (coefficients_stress_eq L B0 Z0 hI n hw.1.le hw.2).1, h0]
    ext i
    fin_cases i
    all_goals simp +zetaDelta [angularExpansion, axialExpansion, profilePoint, angularExponent, axialExponent, transportTail_eq_finite_monomials, coordinateVector]
    all_goals field_simp
    all_goals ring_nf
  · filter_upwards [annularPast_isOpen.mem_nhds ⟨hzt, hs⟩] with ⟨t, x⟩ ⟨ht, hs⟩
    let p := profilePoint t x
    rcases hin p ht hs with hW
    rcases (q_pos hh hh1 (p := p) ht).ne' with hq
    have hP {b i} : let F := physicalUncutPrefix h b (bundleComponent C d i) J; partialS F p = _ ∧ partialZ F p = _ :=
      have e := DFunLike.congr_fun (eventuallyEq_of_mem ((isOpen_lt continuous_fst continuous_const).mem_nhds (x := p) ht) fun q hq ↦ physicalUncutPrefix_eq_finiteProfile hh hh1 b _ J hq).fderiv_eq
      have d n (_ : n ≤ J) := (hB i n).diff _
      ⟨(e _).trans $ partialS_finiteProfile hh hh1 J _ ht d, (e _).trans $ partialZ_finiteProfile hh hh1 J _ ht d⟩
    erw [slowVelocity_components, show slowFlux J h f p = -radialEnergy x * partialZ (physicalUncutPrefix h _ (bundleComponent C d 0) J) p by
          simp [hP.2, slowFlux, finiteProfile, mul_sum, ← sum_neg_distrib, pullback]
          congr 1 with n
          rw [show f.flux n _ = radialFlux h _ (d.axial n) _ from (congrArg (_ * ·) $ ex n 2 hW).symm.trans $ (show (profiles s n).beta = betaFromU _ (slowOrder h n) (profiles s n).axial by
              cases n
              simpa [profiles_zero, slowOrder] using hbase
              apply profiles_beta_eq
              omega) ▸ betaFromU_extended _ _ _ hW.1 $ hW.2.trans_lt hw1, radialFlux, havg, show -CoordinateAlgebra.A h - CoordinateAlgebra.D h = -1 by
              unfold CoordinateAlgebra.D
              linarith, neg_add_eq_sub, rpow_sub_one hq]
          simp [Z, axialCoeff, this, CoordinateAlgebra.D, SimilarityProfile.inner, X]
          ring!, show slowSwirl J h C f p = -partialS (physicalUncutPrefix h (1 / 2 - CoordinateAlgebra.A h) (bundleComponent C d 1) J) p by
          erw [hP.1, funext fun n ↦ partialX_swirl_primitive (hd.phi n) C]
          simp [slowSwirl, angularExponent, finiteProfile, mul_sum, ← sum_neg_distrib]
          congr 1 with n
          simp [pullback, show d.phi n _ = f.phi n _ from ex n _ hW]
          ring_nf, prefixVelocity, prefixPotential, ← potential_eq_scalars, ← AxisymmetricFields.velocity]
    ext i
    fin_cases i
    all_goals simp [velocity_zero, velocity_one, velocity_two, (physicalUncutPrefix_smoothAt hh hh1 (hB _) _ J (p := profilePoint t x) ht).diffAt]
    all_goals try field_simp; ring
    erw [hP.1, physicalUncutPrefix_eq_finiteProfile hh hh1 _ _ _ ht]
    simp [slowAxial, finiteProfile, mul_sum, ← sum_add_distrib, pullback]
    congr 1 with n
    rw [← show d.axial n _ = f.axial n _ from ex n _ hW, havg, sub_add_eq_add_sub, rpow_sub_one hq]
    simp [SimilarityProfile.inner, X]
    ring!
  exact (hpg (ex · _)).comp_tendsto contDiff_profilePoint.continuous_zero.continuousAt
  all_goals grind
end
variable (W : Witness F)
def terminalShift := TerminalHistoryBridge.shift F W.radius
def activeRight := terminalShift W + 3
def _root_.NavierStokes.FinalSlowBase.boxRadius upper :=
  max upper $ NominalConeAssembly.activeRight W
theorem outer_before_shift {t} (ht : 1 / 5 ≤ t) :
    nominalOuterX W < exp (terminalShift W + t) :=
  (nominalOuterX_lt_switch W).trans_le $ (le_exp_log _).trans $ exp_monotone $ by
    unfold terminalShift TerminalHistoryBridge.shift
    linarith
end ConstructedSlowBase
-- === NavierStokes.EntranceAlignedBase ===
namespace EntranceAlignedBase
open NominalConeAssembly hiding activeRight
open ConstructedSlowBase NominalProfile ParametricRadialExtension ReservedPatches SlowFirstOrderEdge SlowRecursion SlowResidualMatching ActualSlowAxis Finset SimilarityProfile NaturalCoefficientBridge ContinuousLinearMap SolenoidalDiagonal JetBounds SlowDivergence FlatCutoff OutgoingTail OutgoingDilation RenormalizedHeatMoment TerminalHistoryBridge ProfileHistories
open PositiveOrderMoments hiding Profile
open SlowStressSupport hiding pressureExponent Smooth region
variable {S}
section
variable {h C eta} {w : R2} (s : Scheme S h C)
section
variable (n)
def axialHist :=
  toRadius $ (asSlowProfiles s).axial n
def angularHist :=
  swirlRadius C $ (asSlowProfiles s).phi n
def fluxHist :=
  fun w ↦ w.1 ^ 2 / 2 * (profiles s n).beta w
theorem toRadius_xProf {f : EvenProfile S} (hw : w.2 ∈ S) : toRadius (xProfile f) w = f w := by
  unfold toRadius xProfile radiusPoint
  simp [sqrt_sq_eq_abs]
  grind [f.2.even]
variable (hw : w.2 ∈ S)
include hw
theorem axialHist_eq :
    axialHist s n w = (profiles s n).axial w := toRadius_xProf hw
theorem angularHist_eq :
    angularHist s n w = angularField C (profiles s n).phi w :=
  congrArg (_ * ·) $ toRadius_xProf hw
end
theorem axialHist_sm n : Smooth S $ axialHist s n :=
  (profiles s n).axial.smooth.congr fun _ hw ↦ toRadius_xProf hw.2
theorem angularHist_sm n : Smooth S $ angularHist s n :=
  (angularField_smooth C _).congr fun _ hw ↦ angularHist_eq s n hw.2
theorem fluxHist_sm n : Smooth S $ fluxHist s n :=
  .mul (by fun_prop) (profiles s n).beta.smooth
theorem axialHist_ext n : exterior s.B S $ axialHist s n :=
  fun _ he R ↦ (toRadius_xProf he).trans ∘ profiles_axial_exterior s n _ he R
theorem angularHist_ext (hn : 0 < n) : exterior s.B S $ angularHist s n :=
  fun _ he R hR ↦ mul_eq_zero_of_right _ $ (toRadius_xProf he).trans $ profiles_phi_exterior s hn _ he R hR
theorem cons_moments_zero (hn : 0 < n) (heta : eta ∈ S) :
    moment s.B 1 (axialHist s n) eta = 0 ∧
    moment s.B 2 (angularHist s n) eta = 0 ∧
    moment s.B 2 (conv n (axialHist s) $ angularHist s) eta = 0 ∧
    moment s.B 1 (fun w ↦ conv n (axialHist s) (axialHist s) w + (profiles s n).pressure w) eta = 0 := by
  simpa [profiles_pressure_eq, pressureFromSource_eq_pressureHistory, moment, conv, axialHist_eq, angularHist_eq, *] using repaired_moment_data s.domain.isOpen (fun j _ ↦ (profiles s j).axial.smooth)
    (actual_pressureGradient_smooth C _ _ n)
    s.B_pos
    (fun z hz R hR ↦ jointRowDensity_exterior hn _ _ _ _
      (fun j _ ↦ profiles_axial_exterior s j z hz R hR)
      (fun _ hj _ ↦ mul_eq_zero_of_right _ $ profiles_phi_exterior s hj z hz R hR)
      $ mul_eq_zero_of_right _ $ exterior_previousOmegaDivX _ n s.B_pos (fun j _ ↦ profiles_beta_exterior s j) z hz R hR)
    (fun _ ↦ profiles_moments s hn) heta

theorem exterior_moment_zero {R} (hR : s.B ≤ R)
    {f} (hf : exterior s.B S f) (m) (hm : ∀ q ∈ S, moment s.B m f q = 0)
    eta (heta : eta ∈ S) :
    moment R m f eta = 0 := by
  simp_all [moment, ← positiveIntegral_eq_primitive s.B_pos, exterior]

-- All exterior orders use the same balance at the radius being read out.
theorem exterior_balance_moment {R} (hR : s.B ≤ R)
    m n {D g frad fax fvisc gprev}
    (hg : Smooth S g) (hfr : Smooth S frad) (hfax : Smooth S fax)
    (hfv : Smooth S fvisc) (hgp : Smooth S gprev)
    (hG : exterior s.B S g) (hFR : exterior s.B S frad)
    (hFA : exterior s.B S fax) (hFV : exterior s.B S fvisc)
    (hgm : ∀ q ∈ S, moment s.B m g q = 0) (hfm : ∀ q ∈ S, moment s.B m fax q = 0)
    (heta : eta ∈ S) (h0 : frad (0, eta) = fvisc (0, eta))
    (hD : EqOn D (fun w ↦
      weighted m (timeOp h (orderExponent h n) g) w + dr frad w +
      weighted m (axialOp h (SlowStressSupport.pressureExponent h n) fax) w -
      dr fvisc w - weighted m (axialOp2 h (orderExponent h $ n - 1) gprev) w)
      (region S)) :
    primitive D (R, eta) = -moment R m (axialOp2 h (orderExponent h $ n - 1) gprev) eta := by
  rcases s.domain with ⟨hS, hd⟩
  have hp {f} (he : EqOn D f $ region S) : primitive D (R, eta) = moment R 0 f eta :=
    intervalIntegral.integral_congr fun r _ ↦ by simp_all [EqOn]
  rw [hp hD, moment_five]
  simp_all [exterior, moment_weighted_zero, moment_dr_boundary hS,
    moment_timeOp_zero hS, moment_axialOp_zero hS, exterior_moment_zero s hR hG m hgm, exterior_moment_zero s hR hFA m hfm]
  all_goals apply_rules [smooth_weighted, smooth_timeOp, smooth_axialOp, smooth_dr]
variable (hbase : s.base.beta = betaFromU s.domain 0 s.base.axial)
include hbase
theorem densities_eq (hn : 0 < n) :
    EqOn (thetaDensity h C (asSlowProfiles s) n)
      (angularDensity h n (fluxHist s) (axialHist s) $ angularHist s) (region S) ∧
    EqOn (zDensity h (asSlowProfiles s) n)
      (axialDensity h n (fluxHist s) (axialHist s) (profiles s n).pressure) (region S) := by
  rcases s.domain.isOpen with hS
  have hv j (_ : j ≤ n) := fluxHist_sm s j
  have hu j (_ : j ≤ n) := axialHist_sm s j
  simp only [EqOn, ← forall_and]
  intro w hw
  rcases hw.2 with hw2
  have hdiv j :
      dr (fluxHist s j) w = -w.1 * axialOp h (orderExponent h j) (profiles s j).axial w := by
    rcases (profiles s j).axial.smooth with hp
    have hq : SmOn (weightedAxial _) (parameterDomain hS).carrier := contDiffOn_fst.mul hp
    grind [(radial_hasDerivAt hS (fluxHist_sm s j) hw2).unique $ ((((((hasDerivAt_pow 2 _).const_mul _).fun_mul $ radial_hasDerivAt hS hp hw2).sub $ (primitive_hasDerivAt hq hw).const_mul _).sub $ (primitive_hasDerivAt (parameterPartial_smooth hq) hw).const_mul _).div_const _).congr_of_eventuallyEq $ .of_forall fun r ↦ by simp only [fluxHist, show (profiles s j).beta = betaFromU s.domain (slowOrder h j) (profiles s j).axial by cases j; simp_all [profiles_zero, slowOrder]; apply profiles_beta_eq; omega, betaFromU_eq_fluxHistory _ _ _ (r, w.2) hw2, fluxHistory]; rfl, weightedAxial_parameterPartial_on hS hp hw2, weightedAxial, SlowStressSupport.axialOp, de, PositiveAxisSystem.dScale, PositiveAxisSystem.a, orderExponent]
  have he j (_ : j ≤ n) := angularHist_sm s j
  rcases smooth_conv hv he with hc
  constructor
  all_goals
    simp (disch := assumption) only [angularDensity, axialDensity, conv, (radial_hasDerivAt hS (smooth_weighted hc 1) hw2).unique $ (hasDerivAt_pow 1 _).fun_mul $ radial_hasDerivAt hS hc hw2, dr_conv,
      axialOp_conv, (radial_hasDerivAt hS (smooth_angularViscousFlux hS $ he n le_rfl) hw2).unique $ ((hasDerivAt_pow 2 _).mul $ radial_hasDerivAt hS (smooth_dr hS $ he n le_rfl) hw2).sub $ (hasDerivAt_id _).mul $ radial_hasDerivAt hS (he n le_rfl) hw2,
      ↓axialOp_add hS (smooth_conv hu hu) (EvenProfile.smooth _),
      (radial_hasDerivAt hS (smooth_axialViscousFlux hS $ hu n le_rfl) hw2).unique $ (hasDerivAt_id _).mul $ radial_hasDerivAt hS (smooth_dr hS $ hu n le_rfl) hw2, Prod.mk.eta, mul_add, ← add_assoc]
    by_cases hR : w.1 = 0
    · have hdz j : dr (axialHist s j) w = 0 := by
        rw [← (radial_hasDerivAt hS (axialHist_sm s j) hw2).deriv, hR]
        exact EvenRadialDescent.deriv_zero_of_even_germ $ .of_forall $ by simp [axialHist, toRadius, radiusPoint]
      simp_all [zDensity, thetaDensity, angularHist, swirlRadius]
    have hf g := (@xProfile_contDiffAt _ hS g (radiusPoint w) (half_pos $ sq_pos_of_ne_zero hR) hw2).of_le (m := 2) $ nat_le_infty 2
    simp [↓hdiv, ← axialOp_congr_germ h (f := toRadius _) (mem_of_superset (continuousAt_snd.preimage_mem_nhds $ hS.mem_nhds hw2) fun _ ↦ toRadius_xProf), add_assoc, ← sum_add_distrib, dr_eq, mul_add, mul_sub, mul_sum, ↓(hf _).differentiableAt two_ne_zero, ↓hf _, show CoordinateAlgebra.L h _ ≠ 0 from s.domain.denominator _ hw2, partialXX_swirlRadius, axialOp2_swirlRadius, partialXX_toRadius, axialOp2_toRadius, timeOp_swirlRadius, timeOp_toRadius, partialX_swirlRadius, axialOp_swirlRadius, partialX_toRadius, axialOp_toRadius, orderExponent, angularExponent, PositiveAxisSystem.a, CoordinateAlgebra.A, thetaDensity, angularCoefficient, transportCoefficient, recurrence, transportLinear,
    swirlRadius, toRadius, radiusPoint, convolution_eq_positiveAxis, PositiveAxisSystem.convolution, asSlowProfiles, ofBeta, angularHist, transportPair, fluxHist, AxisSourceRegularity.axisFactor, congrArg (w.1 ^ 2 / 2 * ·) (toRadius_xProf hw2).symm, axialHist, axialExponent, zDensity, axialCoefficient, axialPressureSource, SlowStressSupport.pressureExponent, pressureExponent]
    field_simp
    ring_nf
    simp only [sum_add_distrib]
    grind [previous.eq_def]
theorem theta_primitive_exterior {R} (hn : 0 < n)
    (hR : s.B ≤ R) (heta : eta ∈ S) :
    primitive (thetaDensity h C (asSlowProfiles s) n) (R, eta) =
      -moment R 2 (axialOp2 h (orderExponent h $ n - 1) (angularHist s (n - 1))) eta := by
  have := profiles_beta_exterior s
  rcases s.domain.isOpen with hS
  have := angularHist_ext s hn
  have := exterior_dr hS (angularHist_sm s n) this
  apply exterior_balance_moment s hR 2 n (hD := (densities_eq s hbase hn).1)
  any_goals solve_by_elim (maxDepth := 12) [smooth_weighted, smooth_conv, angularHist_sm, smooth_angularViscousFlux, exterior_conv_left, fluxHist_sm, axialHist_sm, axialHist_ext]
  all_goals simp_all [exterior, angularViscousFlux, cons_moments_zero s hn, weighted, conv, fluxHist]

end
variable {p : R2} {F}
section
variable (W : Witness F)
theorem exp_right_eq_cone :
    Real.exp (activeRight W) = NominalConeAssembly.activeRight W := by
  unfold activeRight NominalConeAssembly.activeRight terminalShift shift tailEnd
  simp [switchRadius_eq, log_mul, W.radius_pos.ne', exp_add, add_sub_assoc, exp_log W.radius_pos]
  ring
variable {W} (H : Certificate W)
section
variable (lo)
def windowCap := min lo $ min (activeLeft W * exp H.initial.choose) (activeLeft W * exp W.referenceWidth)
def zeroEnd := activeLeft W + (windowCap H lo - activeLeft W) / 4
def cutoffInner := activeLeft W + (windowCap H lo - activeLeft W) / 2
def cutoffStop := activeLeft W + 3 * (windowCap H lo - activeLeft W) / 4
variable {lo} (hlo : activeLeft W < lo)
include hlo
theorem window_order :
    activeLeft W < zeroEnd H lo ∧
    zeroEnd H lo < cutoffInner H lo ∧
    cutoffInner H lo < cutoffStop H lo ∧ cutoffStop H lo < lo ∧
    cutoffStop H lo < activeLeft W * exp W.referenceWidth := by
  have hm : activeLeft W < windowCap H lo := by
    apply lt_min hlo; simp_all [activeLeft_pos W, H.initial.choose_spec.1, W.referenceWidth_pos]
  have hleft : windowCap H lo ≤ lo := min_le_left ..
  have hright : windowCap H lo ≤ activeLeft W * exp W.referenceWidth := by simp [windowCap]
  dsimp [zeroEnd, cutoffInner, cutoffStop]; grind
theorem cutoffStop_lt_patch : cutoffStop H lo < (radialLeft F W.radius .positive) ^ 2 / 2 :=
  lt_trans (window_order H hlo).2.2.2.2 $ by
    simp [radialLeft, mul_pow, (left_pos _ _ W.radius_pos _).le]
    exact lt_of_le_of_lt W.controls.activation_collar_le_Xi $
      lt_trans (W.controls.Xi_lt_heatJoin W.separated) $ lt_trans W.controls.heatJoin_lt_radius $
        lt_mul_right W.radius_pos $ one_lt_exp_iff.2 $ lt_trans F.core.holdStart_pos (clock_inside_wait F .positive).1
end
variable {D} {Q : Profiles D} {lo hi} (M : FiniteModification W Q S lo hi) (hlo : activeLeft W < lo)
def scheme : Scheme S F.h W.norm := by
  have hw := window_order H hlo
  let seed i n := cutoffLift (axisRadius_pos _ _) (nominalComplexDomain_open W)
    (fun _ he ↦ (M.subset he).2) hw.2.2.1
    (hw.2.2.2.2.trans $ lt_sq_of_sqrt_lt $ lt_add_one _)
    ((nominalHierarchy W).coefficients n i)
  refine { modifiedBaseData M with
    seedAxial := seed 1
    seedPhi := seed 0
    seedAxial_exterior := ?_
    seedPhi_exterior := ?_ }
  all_goals
    intro _ _ _ _ _
    apply cutoffLift_zero
    nlinarith [show _ < (modifiedBaseData M).a ^ 2 / 2 from cutoffStop_lt_patch H hlo, (modifiedBaseData M).a_pos, (modifiedBaseData M).a_lt_b, (modifiedBaseData M).b_le_B]
section
variable (hX : 0 ≤ p.1) (hc : p.1 < cutoffInner H lo) (heta : p.2 ∈ S)
include M hlo hX hc heta
theorem modified_ACT_fields :
    Q.f p = (nominalACT W).f p ∧ Q.U p = (nominalACT W).U p := by
  have := window_order H hlo
  have hc' : p.1 ≤ _ := this.2.2.2.2.le.trans' $ by linarith
  choose h1 h2 using W.controls.seed_activation ((M.subset heta).2.2) hc'
  simp only [M.fields p hX heta $ .inl $ by linarith [this.2.2.2.1]]
  exact (W.controls.extended_seed_fields W.heatCoeff W.separated $ hc'.trans W.controls.activation_collar_le_Xi).imp (·.trans h1) (·.trans h2)
theorem base_phi_axial_pressure :
    profile ((nominalHierarchy W).coefficients 0 0) p =
      xProfile (scheme H M hlo).base.phi p ∧
    profile ((nominalHierarchy W).coefficients 0 1) p =
      xProfile (scheme H M hlo).base.axial p ∧
    profile ((nominalHierarchy W).coefficients 0 3) p =
      xProfile (scheme H M hlo).base.pressure p := by
  choose hf1 hf2 using fun X (hXX : (X, p.2).1 ∈ Icc 0 p.1) ↦
    modified_ACT_fields H M hlo hXX.1 (hXX.2.trans_lt hc) heta
  erw [baseFields_phi, baseFields_axial, baseFields_pressure, hf1, hf2,
    (histories_congr_below Q _ _ (M.pressure0 ▸ rfl) hf1 hf2).2]
  apply hierarchy_base_values
  any_goals simpa
  exact (M.subset heta).2.2
end
open SlowDivergence NaturalCoefficientBridge SimilarityProfile in
/-- The same cutoff supplies the seed and base laws at every smaller positive radius. -/
theorem localBase {inner} (hi : 0 < inner) (hcut : inner ≤ cutoffInner H lo) :
    Localization (scheme H M hlo) (nominalHierarchy W) inner ∧
      BaseAgreement (scheme H M hlo) (nominalHierarchy W) inner := by
  rcases (window_order H hlo).2.2.1 with hs
  refine ⟨?L, ?_, ?_, ?_⟩
  · refine ⟨?a, ?b, ?c, hi, hcut.trans_lt $ hs.trans ?r, hcut.trans_lt $ hs.trans $ cutoffStop_lt_patch H hlo, ?_, ?_⟩
    any_goals exact fun _ _ hx hw ↦ cutoffLift_xProfile ?a ?b ?c hs ?r hx $ hw.trans hcut
    exacts [axisRadius_pos _ _, nominalComplexDomain_open W, fun _ he ↦ (M.subset he).2, (window_order H hlo).2.2.2.2.trans $ lt_sq_of_sqrt_lt $ lt_add_one _]
  all_goals intro p hx hc he; try simp [base_phi_axial_pressure H M hlo hx (hc.trans_le hcut) he]
  rw [← localExtension_xProfile ?L hx hc]
  apply xProfile_eq_of_Ioo he hi hx hc.le
  rintro X ⟨h1, h2⟩
  rw [localExtension_xProfile ?L h1.le h2]
  have : X * profile ((nominalHierarchy W).coefficients 0 4) _ = radialFlux _ 0 (nominalACT W).U _ := hierarchy_flux_zero _ _ _ _ _ _ _ ⟨h1, h2.trans (?L).inner_radius⟩ (M.subset he).2
  have ha : average Q.U =ᶠ[𝓝 (X, p.2)] average (nominalACT W).U := by
    filter_upwards [prod_mem_nhds (Ioo_mem_nhds h1 h2) $ M.isOpen.mem_nhds he] with q hq
    refine intervalIntegral.integral_congr fun t ht ↦ (modified_ACT_fields H M hlo ?_ ?_ $ by exact hq.2).2
    all_goals simp_all <;> nlinarith
  erw [baseFields_beta_value _ _ _ _ (p := (X, _)) h1 he]
  grind [radialFlux, (modified_ACT_fields H M hlo (p := (X, _)) h1.le (h2.trans_le hcut) he).2,
    ha.self_of_nhds, partialEta, ha.fderiv_eq]
theorem zero_coefficients (hX : 0 < p.1) (he : p.1 < activeLeft W) (heta : p.2 ∈ S) :
    angularCoefficient F.h (asSlowProfiles $ scheme H M hlo) 0 p = 0 ∧
    axialCoefficient F.h (asSlowProfiles $ scheme H M hlo) 0 p = 0 := by
  choose _ hs using M.subset heta
  have ⟨hphi, hax, hbeta⟩ := (localBase H M hlo (hX.trans ?c) le_rfl).elim (profiles_x_germs · · 0 hX ?c heta)
  apply (fromNatural_coefficients_zero
    _ nominalPressure_eq _
    _ _ _ W.activationTime_pos
    W.referenceWidth_pos W.referenceWidth_small W.kappa
    ⟨⟨hX, he⟩, hs.2⟩ hs).imp (angularCoefficient_congr_germ _ _ ?v ?u _).trans (axialCoefficient_congr_germ _ _ ?v ?u _).trans
  any_goals rintro _ ⟨⟩
  any_goals assumption
  exact hbeta.mono fun _ ↦ congrArg _
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hX ?c) $ M.isOpen.mem_nhds heta] with q ⟨⟨h1, h2⟩, h3⟩
  exact (profiles_zero _ ▸ (base_phi_axial_pressure H M hlo h1.le h2 h3).2.2.symm :)
  grind [window_order H hlo]
theorem nominalLocalBase :
    Localization (scheme H M hlo) (nominalHierarchy W) (nominalInner W) ∧
      BaseAgreement (scheme H M hlo) (nominalHierarchy W) (nominalInner W) ∧
      ZeroOrderSolved (scheme H M hlo) (nominalInner W) :=
  have : nominalInner W < activeLeft W := div_lt_self (activeLeft_pos W) $ by norm_num
  have := window_order H hlo
  and_assoc.1 ⟨localBase H M hlo (nominalInner_pos W) $ by linarith, by constructor <;> intro p hx hp he <;> simp [zero_coefficients H M hlo hx (by linarith) he]⟩
def alignedCoefficients :=
  let L := nominalLocalBase H M hlo
  coefficients L.1 L.2.1 L.2.2 M.contains
theorem aligned_stress_zero n
    (hp : p.1 ≤ activeLeft W ∨ 0 < n ∧ p.1 ≤ zeroEnd H lo) :
    (alignedCoefficients H M hlo).stressTheta n p = 0 ∧
    (alignedCoefficients H M hlo).stressAxial n p = 0 := by
  constructor
  all_goals
    by_cases hx : 0 ≤ p.1
    unfold alignedCoefficients coefficients thetaEven zEven extendCoreZero extendEven extension EvenRadialDescent.descend evenCorrection stress primitive thetaDensity zDensity radiusPoint
    simp only [halfPlaneExtension_eq _ hx, comp_apply]
    rw [intervalIntegral.integral_congr_uIoo (g := 0)]
    simp
    intro R hR
    cases n
    any_goals simp (disch := grind [lt_sqrt, uIoo, ParameterWindow.parameterMap_mem, pow_pos, activeLeft_pos, window_order]) [zero_coefficients, (localBase H M hlo _ le_rfl).elim profiles_inner_tangential]
    apply extendCoreZero_zero_left
    all_goals grind [nominalInner_pos]
theorem aligned_stresses_exterior (hn : 0 < n) :
    let s := scheme H M hlo
    (2 ≤ n → Exterior s.B S (stress 2 $ thetaDensity F.h W.norm (asSlowProfiles s) n)) ∧
    Exterior s.B S (stress 1 $ zDensity F.h (asSlowProfiles s) n) := by
  intro s
  rcases s.domain.isOpen with hS
  constructor
  intro h
  all_goals
    intro eta heta R hR
    have previous_zero {g b m} hg hG hm :
        moment R m (axialOp2 F.h b g) eta = 0 :=
      moment_axialOp_zero hS (smooth_axialOp hS hg _ s.domain.denominator) _ m
        (exterior_axialOp hS hg hG _ _ · · R hR)
        (fun _ ↦ moment_axialOp_zero hS hg _ m (hG · · R hR)
          (exterior_moment_zero s hR hG m hm)) heta
    unfold stress
  rw [theta_primitive_exterior s rfl hn hR heta,
    previous_zero (angularHist_sm s _) (angularHist_ext s $ by omega)
      fun _ he ↦ (cons_moments_zero s (by omega) he).2.1]
  simp
  have hu j (_ : j ≤ n) := axialHist_sm s j
  rcases axialHist_sm s n with hA
  rw [exterior_balance_moment s hR 1 n hA
    (smooth_conv (fun j _ ↦ fluxHist_sm s j) hu)
    ((smooth_conv hu hu).add (profiles s n).pressure.smooth) (smooth_axialViscousFlux hS hA)
    (axialHist_sm s _) _ _ _ _ _ _
    heta (by simp [conv, fluxHist, axialViscousFlux])
    (by simpa [EqOn, axialDensity, weighted] using (densities_eq s rfl hn).2),
    previous_zero (axialHist_sm s _) _
      fun q hq ↦ if h : n - 1 = 0 then h ▸ by simp [moment, axialHist_eq s 0 (w := (_, q)) hq, profiles_zero]; exact (baseFields_mass _ _ _ _ (sqrt_nonneg _)).trans (modified_mass_zero M q hq) else (cons_moments_zero s (by omega) hq).1]
  simp
  all_goals
    intro q hq
    simp +contextual [conv, axialViscousFlux, axialHist_ext s _ q hq, profiles_pressure_exterior s hn _ hq, exterior_dr hS hA (axialHist_ext s n) q hq, ↓cons_moments_zero s hn hq]
theorem aligned_stress_zero_right (hn : 2 ≤ n) (hp : nominalOuterX W ≤ p.1) :
    (alignedCoefficients H M hlo).stressTheta n p = 0 ∧
    (alignedCoefficients H M hlo).stressAxial n p = 0 :=
  (aligned_stresses_exterior H M hlo $ by omega).elim fun h1 h2 ↦
    coefficients_stress_zero_right _ _ _ _ n (nominalOuterRadius_pos W).le (h1 hn) h2 $ nominalOuterRadius_square W ▸ hp
end
variable {W : Witness F} (H) {d : ModulatedProfileAssembly.LoopData W} (v : ModulatedProfileAssembly.Witness d)
def modulatedScheme :=
  scheme H v.finiteModification d.after_initial
def modulatedCoefficients : Coefficients :=
  alignedCoefficients H v.finiteModification d.after_initial
theorem modulated_smooth : SmoothCoefficients $ modulatedCoefficients H v :=
  coefficients_smooth ..
theorem aligned_first_eq {p} (hp : exp (terminalShift W + 1) < p.1) (heta : p.2 ∈ uIcc1) :
    stressPair (modulatedCoefficients H v) 1 p = (stressX (normalization F W.radius) F.data (terminalShift W) p, 0) := by
  let M := v.finiteModification
  let S := v.slowParameters
  have hM := M.isOpen
  refine EqOn.of_subset_closure ?_ (stressPair_smooth (coefficients_smooth ..) 1).continuous.continuousOn
    (((stressX_contDiffOn _ _ _).prodMk contDiffOn_const).continuousOn.mono fun q hq ↦ (exp_pos _).trans hq.1)
    (prod_mono_right Ioo_subset_Icc_self) (by
      change Ioi (exp (terminalShift W + 1)) ×ˢ uIcc1 ⊆
        closure (Ioi (exp (terminalShift W + 1)) ×ˢ uIoo1)
      rw [closure_prod_eq, closure_Ioo $ by norm_num]
      exact prod_mono_left subset_closure) ⟨hp, heta⟩
  intro p hp
  let G := angularField W.norm (baseFields (nominalDomain W) W.norm W.profiles $ nominalParameters_domain W).phi
  have hGS : Smooth S G := (angularField_smooth W.norm _).mono $ prod_mono_right M.subset
  have hXo := (outer_before_shift W $ by norm_num).trans hp.1
  have hp_pos := (nominalOuterX_pos W).trans hXo
  have hetaq2 := M.contains $ mem_Icc_of_Ioo hp.2
  let R := sqrt $ 2 * p.1
  have hR : nominalOuterRadius W < R := sqrt_lt_sqrt (by linarith [nominalOuterX_pos W]) $ by linarith
  have hRp : 0 < R := by positivity
  have hs_sq  := congrArg Prod.fst $ sq_half hp_pos.le
  let s_al := modulatedScheme H v
  have hang_germ q (hq : q ∈ S) : angularHist s_al 0 =ᶠ[𝓝 (R, q)] G := by
    filter_upwards [(isOpen_Ioi.prod hM).mem_nhds ⟨hR, hq⟩] with z ⟨h1, h2⟩
    rw [angularHist_eq s_al 0 h2, profiles_zero]
    exact congrArg (fun x ↦ _ * (_ * x)) (M.fields (z.1 ^ 2 / 2, z.2) (by positivity) h2 $ .inr $ (modification_before_outer M).trans $ by nlinarith [nominalOuterRadius_square W, nominalOuterRadius_pos W, mem_Ioi.1 h1]).1
  have h1 {b' u v} (hu : Smooth S u)
      (hv : Smooth S v) (hmuv : ∀ q ∈ S, moment R 2 u q = moment R 2 v q)
      {q} (hq : q ∈ S) (hbv : u (R, q) = v (R, q)) :
      moment R 2 (axialOp F.h b' u) q = moment R 2 (axialOp F.h b' v) q := by
    rw [moment_axialOp hM hu F.h 2 hq, moment_axialOp hM hv F.h 2 hq, hmuv q hq, hbv, (moment_hasDerivAt hM hu 2 hq).unique $ (moment_hasDerivAt hM hv 2 hq).congr_of_eventuallyEq $ eventually_of_mem (hM.mem_nhds hq) hmuv]
  have hvisc : moment R 2 (axialOp2 F.h (orderExponent F.h 0) $ angularHist s_al 0) p.2 = moment R 2 (axialOp2 F.h _ G) p.2 :=
    h1 (smooth_axialOp hM (angularHist_sm s_al 0) F.h s_al.domain.denominator) (smooth_axialOp hM hGS F.h s_al.domain.denominator)
      (fun q hq ↦ h1 (angularHist_sm s_al 0) hGS (fun q hq ↦ by
        have hI {D'} (P : Profiles D') {f} (hf : ∀ r, f (r, q) = r / W.norm * (W.norm * P.f (r ^ 2 / 2, q))) : moment R 2 f q = P.I (p.1, q) := by
          refine hs_sq ▸ (intervalIntegral.integral_congr fun r _ ↦ ?_).trans (massHistory_of_composition (u := fun w ↦ P.H (w.1 ^ 2 / 2, w.2)) hRp.le fun _ _ ↦ rfl)
          simp [hf, weightedAxial, Profiles.H]
          field_simp [W.axis.normalization_pos.ne']
        rw [hI v.profiles fun r ↦ by
            rw [angularHist_eq s_al 0 hq, profiles_zero]
            rfl,
          hI W.profiles fun r ↦ rfl]
        exact congrFun (v.restored q hq.1 _ $ (modification_before_outer M).trans hXo.le) 1) hq (hang_germ q hq).self_of_nhds) hetaq2 $ axialOp_congr_germ F.h $ hang_germ _ hetaq2
  have habs := abs_le.2 $ mem_Icc_of_Ioo hp.2
  refine Prod.ext (((coefficients_stress_eq
 _ _ _ _ 1 hp_pos.le habs).1.trans $ stress_of_pos 2 _ hRp).trans ?_) $ (coefficients_stress_eq _ _ _ _ 1 hp_pos.le habs).2.trans $ (aligned_stresses_exterior _ _ _ one_pos).2 _ hetaq2 _ hR.le
  have hG := hGS.mono $ prod_mono_right $ Ioo_subset_Icc_self.trans M.contains
  have hGE : ∀ r, 0 < r → ∀ q ∈ uIoo1, G (r, q) = W.E (r ^ 2 / 2, q) := fun r hr q hq ↦
    (baseFields_angular _ _ _ _ W.axis.normalization_pos hr.le).trans (W.E_eq_sqrt_f $ by positivity).symm
  have hmatch := fun q hq X (hXo : nominalOuterX W ≤ X) ↦ (W.heat_agreement (p := (X, q)) (W.controls.heatJoin_lt_radius.trans $
      (nominalOuterX_gt_radius W).trans_le hXo) $ mem_Icc_of_Ioo hq).2.1
  rcases normalized_coordinates F.h_pos F.h_lt_half hp.2 with ⟨ht_n, hq_n, he_n⟩
  have hz := heated_nominal_axial_viscosity F W.heat F.h_lt_half ht_n
    _ hG hGE hmatch (fun q hq ↦ (W.five_moments $ mem_Icc_of_Ioo hq).angular_zero.trans
      (W.heat.renormalized_zero q $ mem_Icc_of_Ioo hq).symm) p.2
  have he_op r (hr : 0 < r) : axialOp2 F.h (orderExponent F.h 0) G (r, p.2) = deriv (deriv $ uTheta F.h W.E (p.2 ^ 2) r) p.2 := by
    simp [normalized_axial_viscosity F.h_pos F.h_lt_half hG hGE hp.2 hr, orderExponent, slowOrder]
    rfl
  erw [theta_primitive_exterior s_al rfl one_pos hR.le hetaq2, neg_neg, hvisc]
  simp only [stressX_eq_radialStress _ _ _ hp_pos]
  congr 1
  unfold moment
  rw [intervalIntegral.integral_of_le hRp.le, setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ congrArg (r ^ 2 * ·) $ he_op r hr.1, eq_neg_of_add_eq_zero_left $ (split_positive_integral hz.1 hRp).trans hz.2, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr_pos := hRp.trans hr
  let pt := (p.2 ^ 2, r ^ 2 / 2, p.2)
  rw [← physicalSource_radial_scaled _ _ _ ht_n hr_pos hq_n he_n]
  refine (neg_mul_eq_mul_neg _ _).trans $ congrArg (r ^ 2 * -·) $ EventuallyEq.deriv_eq $ EventuallyEq.deriv ?_
  filter_upwards [(continuousAt_const.prodMk $ continuousAt_const.prodMk $ continuousAt_id' _).eventually $ (show ContinuousAt (X F.h) pt from (inner_smoothAt F.h_pos F.h_lt_half ht_n).continuousAt.fst).eventually $ Ioi_mem_nhds $ (mem_Ioi.mp hp.1).trans_le $ by
      simp [X, show q F.h pt = 1 from hq_n, pt]
      nlinarith [mem_Ioi.1 hr]] with z hqT
  rw [uTheta_eq_similarity_pullback, pullback, SimilarityProfile.inner, hmatch _ (eta_mem_interior F.h_pos F.h_lt_half ht_n) _ ((outer_before_shift W $ by norm_num).trans hqT).le]
  exact physicalAngular_eq_terminal F W.radius_pos W.heatCoeff ht_n (by positivity) $ by
    have hp := (exp_pos _).trans hqT
    unfold terminalShift shift at hqT
    linarith [log_div hp.ne' (switchRadius_pos F W.radius_pos).ne', (lt_log_iff_exp_lt hp).2 hqT]
open CoordinateAlgebra Profiles AxisSourceRegularity intervalIntegral
section
variable (hX : 0 ≤ p.1) (heta : |p.2| ≤ 1)
include hX heta
theorem modulated_zero_fields :
    (modulatedCoefficients H v).phi 0 p = W.norm * v.profiles.f p ∧
    (modulatedCoefficients H v).axial 0 p = v.profiles.U p ∧
    (modulatedCoefficients H v).pressure 0 p = v.profiles.pressure p := by
  and_intros
  all_goals
    refine (extendedCoefficient_eq _ _ 0 _ hX heta).trans $ profiles_zero _ ▸ ?_
    apply_rules [baseFields_phi, baseFields_axial, baseFields_pressure]

open ReferenceBounds FiniteModification HasDerivAt in
theorem modulated_leading_pair_eq :
    stressPair (modulatedCoefficients H v) 0 p =
      (theta v.profiles F.h p, axial v.profiles F.h p) := by
  let P := v.profiles
  let M := v.finiteModification
  choose L B0 Z0 using nominalLocalBase H M d.after_initial
  unfold stressPair modulatedCoefficients alignedCoefficients
  simp [coefficients_stress_eq, hX, heta]
  unfold thetaStress zStress fromRadius axial theta stress primitive
  rcases p with ⟨X, eta⟩
  rcases hX.eq_or_lt with rfl | hX
  simp
  generalize e : sqrt (2 * X) = R
  have hR : 0 < R := e ▸ by positivity
  obtain rfl : X = R ^ 2 / 2 := by grind
  rcases contains M $ abs_le.1 heta with heS
  have wAux_deriv m {src ψ} hsrc hF R :=
    have hq := div_const (hasDerivAt_pow 2 R) 2
    have hw := halfPlane M _ (by positivity) eta heS
    neg $ add ((@primitive_hasDerivAt _ src hsrc _ hw).comp R hq |>.div_const $ CoordinateAlgebra.L F.h eta) $ fun_mul (hasDerivAt_pow (2 * m) R) $ comp R (radialPartial_hasDerivAt (@radialPartial_smooth _ ψ hF) hw) hq
  let g : SlowProfiles := ⟨zeroSequence (W.norm * P.f ·), zeroSequence P.U,
    zeroSequence $ radialFlux F.h 0 P.U, zeroSequence P.pressure⟩
  rcases wAux_deriv 2 (angularSource_smooth P F.h) P.f_smooth with W2
  rcases wAux_deriv 1 (axialSource_smooth P F.h) P.U_smooth with W1
  simp [hR] at W2 W1 ⊢
  rw [integral_eq_sub_of_hasDerivAt_of_le hR.le (HasDerivAt.continuousOn fun r _ ↦ W2 r) (fun r hr ↦ congr_deriv (W2 r) ?_) $ slice_ii (thetaDensity_smooth L B0 Z0 0) heS, integral_eq_sub_of_hasDerivAt_of_le hR.le (HasDerivAt.continuousOn fun r _ ↦ W1 r) (fun r hr ↦ congr_deriv (W1 r) ?_) $ slice_ii (zDensity_smooth L B0 Z0 0) heS]
  · unfold angularLag axialLag Profiles.H primitive radialPartial partialX
    simp [P]
    constructor
    all_goals field_simp [ne_of_gt $ v.positive_f hX $ abs_le.mp heta]
    ring
  all_goals
    replace hr := hr.1
    rcases half_pos $ pow_pos hr 2 with hwX
    rcases halfPlane M _ hwX.le eta heS with hw
    rcases P.f_smooth.contDiffAt_open d.domain.isOpen hw with hs
    first
    | unfold thetaDensity radiusPoint angularSource StressAlgebra.angularSource Profiles.H
      erw [@angularCoefficient_congr_germ _ _ _ g, angular_zero_formula, H_radialPartial P hw, parameterPartial_H P hw]
    | unfold zDensity radiusPoint axialSource StressAlgebra.axialSource StressAlgebra.velocityExponent
      erw [@axialCoefficient_congr_germ _ _ _ g, axial_zero_formula]
      unfold axialExponent pressureExponent
    unfold T Z
    simp [g, zeroSequence, partialX_const_mul _ hs.diffAt, partialEta_const_mul _ hs.diffAt, secondX_const_mul _ hs, show partialX _ _ = _ from radialPartial_pressure P hw, W_formula P _ hw, radialFlux, angularExponent]
    unfold partialX partialEta radialPartial timeCoeff axialCoeff CoordinateAlgebra.A Ubar parameterPartial CoordinateAlgebra.D StressAlgebra.axialExponent StressAlgebra.coordinateFactor CoordinateAlgebra.d
    field_simp [(modulatedScheme H v).nonzero_scale]
    ring
    all_goals
      try rintro _ ⟨⟩
      filter_upwards [prod_mem_nhds (Ioi_mem_nhds hwX) $ M.isOpen.mem_nhds heS] with q hq
      unfold asSlowProfiles ofBeta axisFactor
      simp [profiles_zero]
      first
      | apply baseFields_phi
      | apply baseFields_pressure
      | apply baseFields_axial
      | erw [baseFields_beta_value _ _ _ _ hq.1 hq.2]
        exact mul_div_cancel₀ _ hq.1.ne'
      all_goals exact le_of_lt hq.1
end
theorem modulated_stress_zero_right n (hp : NominalConeAssembly.activeRight W ≤ p.1) (heta : p.2 ∈ uIcc1) :
    (modulatedCoefficients H v).stressTheta n p = 0 ∧ (modulatedCoefficients H v).stressAxial n p = 0 := by
  have hp' := exp_right_eq_cone W ▸ hp
  have hp0 := (exp_pos _).trans_le hp'
  rcases n with _ | _ | n
  simpa [stressPair] using (modulated_leading_pair_eq H v hp0.le $ abs_le.mpr heta).trans $ LeadingStressWeights.stress_zero_after v hp heta
  · have heq := aligned_first_eq H v (p := p)
      ((exp_lt_exp.2 $ add_lt_add_right (by norm_num) _).trans_le hp') heta
    rw [stressX, profileStress_factorization, edge_of_nonpos] at heq
    simpa [stressPair] using heq
    exact sub_nonpos.2 $ (le_log_iff_exp_le hp0).2 hp'
  exact aligned_stress_zero_right _ _ _
    le_add_self $ (outer_before_shift W $ by norm_num).le.trans hp'
theorem modulated_quotients_smooth (hc : 0 < c) n :
    Sm $ higherStressQuotient (modulatedCoefficients H v)
      (activeZeta c (log $ activeLeft W) $ activeRight W) n := by
  unfold higherStressQuotient
  split_ifs
  exact contDiff_const
  apply contDiff_iff_contDiffAt.2
  intro w
  by_cases hR : w.1 ∈ Ioo (activeLeft W) (exp $ ConstructedSlowBase.activeRight W)
  exact (((radialWeight_smooth hc _ _).comp contDiff_fst).contDiffAt.inv (by grind [radialWeight_pos, exp_log, activeLeft_pos])).smul (stressPair_smooth (modulated_smooth H v) n).contDiffAt
  apply contDiff_zero_fun.contDiffAt.congr_of_eventuallyEq
  filter_upwards [continuousAt_fst.eventually $ isClosed_Icc.compl_mem_nhds (hR $ Icc_subset_Ioo (window_order H d.after_initial).1 (outer_before_shift W $ by norm_num) ·)] with p hp
  simp [stressPair, modulatedCoefficients]
  grind [aligned_stress_zero, aligned_stress_zero_right]
open FinalSlowBase in
theorem exists_weightedScales {c} (hc : 0 < c) upper B :
    ∃ a, B ≤ a 0 ∧ AdmissibleScales F.h
      (fun j w ↦ (coefficientBundle W.norm (modulatedCoefficients H v) j w,
        higherStressQuotient (modulatedCoefficients H v)
          (activeZeta c (log $ activeLeft W) (activeRight W)) j w))
      (innerBox 0 $ boxRadius W upper) a :=
  exists_admissibleScales
    (fun j ↦ (coefficientBundle_smooth (modulated_smooth H v) _ j).prodMk $ modulated_quotients_smooth H v hc j)
    F.h_pos (innerBox_isCompact _ _) B
def scales {c : ℝ} (hc : 0 < c) (upper : ℝ) (B : ℕ) : ℕ → ℕ :=
  (exists_weightedScales H v hc upper B).choose
variable {c : ℝ} (hc : 0 < c) (upper B)
theorem scales_weighted m :
    let left := Real.log (NominalConeAssembly.activeLeft W)
    let right := activeRight W
    let f := stressPair (modulatedCoefficients H v)
    ∃ D, 0 < D ∧ ∃ N, ∀ q, 0 < q → q ≤ 1 → ∀ w ∈ activeWindow left right,
      ‖blownJet m (fun y ↦ slowSum (scales H v hc upper B) F.h f y - f 0 y.2) (q, w)‖ ≤
        D * q ^ F.h * activeZeta c left right w * (activeDelta left right w)⁻¹ ^ N := by
  intro left right f
  have hl :=
    (log_lt_iff_lt_exp $ activeLeft_pos W).2 $ (activeLeft_lt_Xi W).trans $ (W.controls.Xi_lt_heatJoin W.separated).trans $ W.controls.heatJoin_lt_radius.trans $ (nominalOuterX_gt_radius W).trans $ outer_before_shift W le_rfl
  let a := scales H v hc upper B
  let h := F.h
  let o : ℕ → Inner → ℝ := fun _ _ ↦ 1
  have hf1 := stressPair_smooth (modulated_smooth H v) 1
  have hq := modulated_quotients_smooth H v hc
  have hab : left < right := by
    dsimp [right, activeRight]
    linarith
  obtain hK := innerBox_isCompact 0 _
  have hzs : Sm (activeZeta c left right) := (radialWeight_smooth hc left right).comp contDiff_fst
  obtain ha := (exists_weightedScales H v hc upper B).choose_spec.2.map (fun j ↦ (coefficientBundle_smooth (modulated_smooth H v) _ j).prodMk $ hq j) _ $ norm_snd_le ..
  choose A _ hA using exists_stage_blown_power_bound (f := o) (fun _ ↦ contDiff_const) hK a h 1
  choose G _ hG using normalized_correction_bound F.h_pos hq hK ha
  let F0 (w : Inner) := (activeZeta c left right w, f 1 w)
  have hF : RadialJets uIcc1 c left right F0 := by
    let l := log (zeroEnd H d.modulation.left) - left
    have h0 := log_lt_log (activeLeft_pos W) (window_order H d.after_initial).1
    have he (x : ℝ) (hx : x < l) : exp (left + x) ≤ zeroEnd H d.modulation.left := by
      rw [← exp_log ((activeLeft_pos W).trans (window_order H d.after_initial).1)]
      exact exp_le_exp.mpr (by dsimp [l] at hx; linarith)
    refine radialPullback_jets isCompact_Icc (uniqueDiffOn_Icc $ neg_lt_self one_pos)
      hab hc isOpen_univ ((hzs.prodMk hf1).comp $ by unfold expChart; fun_prop).contDiffOn (subset_univ _) ?_ ?_
    · refine ⟨fun w ↦ (edge 4 (right - left - w.2), 0), 0, l, sub_pos.mpr h0,
        univ, isOpen_univ, subset_univ _, (((edge_contDiff four_pos).comp $ by fun_prop).prodMk contDiff_const).contDiffOn, ?_⟩
      intro eta _ x _ hx
      have h := aligned_stress_zero H v.finiteModification d.after_initial 1
        (p := (exp (left + x), eta)) (.inr ⟨one_pos, he x hx⟩)
      simp [leftChart, F0, expChart, f, modulatedCoefficients, stressPair, h.1, h.2,
        activeZeta, radialWeight, weight, exp_pos, sub_sub]
    · refine ⟨fun w ↦ (w.2 ^ 3 * edge c (right - left - w.2),
          (stressFactor (normalization F W.radius) F.data (terminalShift W) w, 0)),
        3, 1, one_pos, univ, isOpen_univ, subset_univ _, ?_, ?_⟩
      · exact ((contDiff_snd.pow 3 |>.mul ((edge_contDiff hc).comp $ by fun_prop)).prodMk
          ((stressFactor_contDiff ..).prodMk contDiff_const)).contDiffOn
      intro eta heta x hx hxd
      have hp : exp (terminalShift W + 1) < exp (right - x) := exp_lt_exp.mpr $ by
        dsimp [right, activeRight]; linarith
      have he := aligned_first_eq H v (p := (exp (right - x), eta)) hp heta
      have hx' : terminalShift W + 3 - (right - x) = x := by dsimp [right, activeRight]; ring
      have hr : right - (right - x) = x := by ring
      simp [rightChart, expChart, F0, f, he, stressX, xChart, hx', hr,
        SlowFirstOrderEdge.profileStress_factorization, smul_eq_mul, activeZeta, radialWeight, weight, exp_pos]
      <;> field_simp [hx.ne'] <;> ring
  obtain ⟨C, hC, N, hb⟩ := (hF.precomp_linear (snd ℝ ℝ Inner)).bounds_one m
  let T : (ℝ × Inner) →L[ℝ] LinR (ℝ × Inner) Inner :=
    let B := (lsmul ℝ ℝ).bilinearComp (fst ℝ ℝ Inner) (snd ℝ ℝ Inner)
    B + B.flip
  simp [higherStressQuotient, -Prod.forall] at hA hG
  rcases finite_prefix_ub A 1 m with ⟨a', ha1, hA'⟩
  rcases finite_prefix_ub G 1 m with ⟨g, hg1, hG'⟩
  refine ⟨(‖T‖ + 1) * 2 ^ m * max a' g * C, by positivity, N, fun q q0 hq1 w hw@⟨hwa, hwb⟩ ↦ ?_⟩
  rcases annulus_log hwa with ⟨hw0, hlog⟩
  have hq2 := rpow_le_rpow_of_exponent_ge q0 hq1 $ le_mul_of_one_le_left F.h_pos.le one_le_two
  have hwK : w ∈ innerBox 0 _ :=
    ⟨⟨hw0.le, (exp_right_eq_cone W ▸ hwa.2.le).trans $ le_max_right upper _⟩, hwb⟩
  have hs : SmAt (slowStage a h o 1 ∘ scaleMap q) (1, w) := (slowStage_smoothAt (fun _ ↦ contDiff_const) $ by simpa).comp _ (scaleMap q).contDiff.contDiffAt
  have h3 := (slowSum_smoothAt ha.strictMono hq h $ by simpa).comp (1, w) (scaleMap q).contDiff.contDiffAt
  have : ∀ᶠ y in 𝓝 (q, w), slowSum a h f y - f 0 y.2 = slowStage a h o 1 y • f 1 y.2 + activeZeta c left right y.2 • slowSum a h (higherStressQuotient (modulatedCoefficients H v) $ activeZeta c left right) y := by
    filter_upwards [prod_mem_nhds (Ioi_mem_nhds q0) $ (isOpen_Ioo.preimage continuous_fst).mem_nhds hwa] with y hy
    simp [slowSum, positiveSum, potentialSum, higherStressQuotient]
    rw [← ((hasSum_ite_eq 1 _).add $ (summable_cutStage (realScales_tendsto $ show StrictMono a from ha.strictMono) continuous_fst.continuousAt hy.1 $ positiveCoefficient h _).hasSum.const_smul _).tsum_eq]
    exact tsum_congr fun j ↦ by
      rcases j with _ | _ | j
      all_goals simp [o, f, slowStage_eq, cutStage, positiveCoefficient, powerStage, powerCoefficient, smul_smul, higherStressQuotient, activeZeta, mul_assoc, mul_comm, mul_left_comm, (radialWeight_pos hy.2).ne']
  let U (y : Chart) := (slowStage a h o 1 y, slowSum a h
    (higherStressQuotient (modulatedCoefficients H v) $ activeZeta c left right) y)
  have he : ((fun y ↦ slowSum a h f y - f 0 y.2) ∘ scaleMap q) =ᶠ[𝓝 (1,w)]
      fun y ↦ T (U (scaleMap q y)) (F0 y.2) :=
    (EventuallyEq.comp_tendsto this $ (scaleMap q).continuous.tendsto' _ _ $ by simp).trans
      (.of_forall fun _ ↦ by simp [U, T, F0, ContinuousLinearMap.bilinearComp])
  rw [blownJet, (he.iteratedFDeriv ℝ m).self_of_nhds]
  have hq0 := rpow_nonneg q0.le h
  have hsmall k (hk : k ≤ m) : ‖jDeriv k (U ∘ scaleMap q) (1,w)‖ ≤ max a' g * q ^ h :=
    prod_jet_le hs h3 ((hA k q q0 w hwK).trans $ by
      grw [hA' k hk, le_max_left a' g, hq2]) ((hG k q q0 hq1 w hwK).trans $ by
      grw [hG' k hk, le_max_right a' g, hq2])
  refine (bilinear_jet_bound_at T (hs.prodMk h3) ((hzs.prodMk hf1).comp contDiff_snd).contDiffAt
    le_rfl hsmall (fun k hk ↦ hb () (1,w) ⟨hw, trivial⟩ k hk)).trans ?_
  simp only [JetContext.pullback, Function.comp_apply, coe_snd', Pi.zero_apply, neg_zero, rpow_zero, mul_one]
  calc
    _ = ‖T‖ * 2 ^ m * max a' g * C * q ^ h * activeZeta c left right w * (activeDelta left right w)⁻¹ ^ N := by unfold activeDelta activeZeta; ring
    _ ≤ _ := by
      have : 0 < activeZeta c left right w := radialWeight_pos hwa
      have : 0 < activeDelta left right w := edgeDistance_pos hlog
      gcongr <;> linarith
end EntranceAlignedBase
end

noncomputable section
open Filter Function MeasureTheory Set WeightedClasses RadialPullback SmoothFourierData

-- === NavierStokes.TemporalMeanUpdate ===
namespace TemporalMeanUpdate
open TorusInverse TorusAverages ChartScales
open scoped Interval
open Complex PressureStream SmoothFamilyTorusInverse UniformFourierAlias CommonCoverSolve
abbrev coverMap (n : ℕ) : LinR Plane Plane :=
  (coverPower n).toContinuousLinearMap

end TemporalMeanUpdate

-- === NavierStokes.MeanIncrementBounds ===
namespace MeanIncrementBounds
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {s : StripData D} {x : D}
abbrev Field (D : Type) := ℕ → D → ℝ
structure Triple (D : Type) where
  radial : Field D
  angular : Field D
  axial : Field D
def updated (m h : Triple D) : Triple D :=
  ⟨m.radial + h.radial, m.angular + h.angular, m.axial + h.axial⟩
namespace Triple

/-- A predicate on each of the three components of a mean field. -/
structure Holds (Pr Pt Pz : Field D → Prop) (m : Triple D) : Prop where
  radial : Pr m.radial
  angular : Pt m.angular
  axial : Pz m.axial

abbrev All (P : Field D → Prop) := Holds P P P

theorem All.map {P Q : Field D → Prop} {m}
    (hm : All P m) (h : ∀ {f}, P f → Q f) : All Q m := by
  cases hm
  constructor
  all_goals grind

theorem All.updated {P : Field D → Prop} {m v}
    (hm : All P m) (hv : All P v) (h : ∀ {f g}, P f → P g → P (f + g)) :
    All P (updated m v) := by
  cases hm
  cases hv
  constructor
  all_goals aesop

end Triple
structure Operators (D : Type) where
  epsilon : Nseq
  radialFrequency : Nseq
  fastCoefficient : Nseq
  radius : D → ℝ
  radialProfile : D → ℝ
  eR : D
  eZ : D
  eT : D
  vR : D
  vT : D
namespace Operators
variable (o : Operators D)
def invRadius : Field D := fun _ x ↦ (o.radius x)⁻¹
section
variable (f : Field D)
def dr :=
  graphDerivative o.radialFrequency o.radialProfile o.eR o.vR f
def dz :=
  fun n x ↦ o.epsilon n * rDeriv (f n) x o.eZ
def slowTime :=
  fun n x ↦ -(o.epsilon n * rDeriv (f n) x o.eT)
def fastTime :=
  fun n x ↦ o.fastCoefficient n * rDeriv (f n) x o.vT
def time :=
  o.slowTime f + o.fastTime f
end
variable (c : ℝ) (f : Field D)
def radialDiv : Field D :=
  o.dr f + c • (o.invRadius * f)
def viscosity : Field D :=
  fun n x ↦ o.epsilon n *
    (o.dr (o.dr f) n x + o.invRadius n x * o.dr f n x +
      o.dz (o.dz f) n x - c * (o.invRadius n x * (o.invRadius n x * f n x)))

/-- Time evolution with radial and axial fluxes, before subtracting viscosity. -/
@[simp] abbrev transportBalance (d : ℝ) (v R Z : Field D) :=
  o.time v + o.radialDiv d R + o.dz Z

@[simp] def flux d k v R Z T :=
  o.time v + o.radialDiv d R + o.dz Z - o.viscosity k v - o.radialDiv d T

end Operators
def SmoothOn U (f : Field D) := ∀ n, SmOn (f n) U
def Agree U (f g : Field D) := ∀ n, EqOn (f n) (g n) U
namespace SmoothOn
variable {U : Set D} {f g : Field D} (hf : SmoothOn U f) (hU : IsOpen U) (o : Operators D)
include hf
section
variable (hg : SmoothOn U g)
include hg
theorem add : SmoothOn U (f + g) :=
  fun n ↦ (hf n).add $ hg n
theorem mul : SmoothOn U (f * g) :=
  fun n ↦ (hf n).mul $ hg n
end
theorem neg : SmoothOn U $ -f := fun n ↦ (hf n).neg
theorem smul (c : ℝ) : SmoothOn U $ c • f :=
  fun n ↦ (hf n).const_smul c
include hU
theorem directional v :
    SmoothOn U fun n x ↦ rDeriv (f n) x v :=
  fun n ↦ ((hf n).fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const
theorem dz :
    SmoothOn U $ o.dz f := fun n ↦ contDiffOn_const.mul $ hf.directional hU _ n
end SmoothOn
theorem class_congr {f g : Field D} {w α} (hf : MemClass s w α f) (h : Agree s.domain g f) : MemClass s w α g :=
  hf.congr (h · |>.symm)
namespace Operators
variable {U : Set D} (hU : IsOpen U) (o : Operators D) {f g : Field D}
theorem dr_germ {f g n}
    (h : GermEq x (f n) (g n)) : GermEq x (o.dr f n) (o.dr g n) := by
  filter_upwards [h.fderiv (𝕜 := ℝ)]
  unfold dr graphDerivative
  simp_all

theorem dz_germ {f g n}
    (h : GermEq x (f n) (g n)) : GermEq x (o.dz f n) (o.dz g n) :=
  h.fderiv.fun_comp (o.epsilon n * · o.eZ)

include hU
section
variable (hf : SmoothOn U f) (hg : SmoothOn U g)
include hf hg
theorem dr_add :
    Agree U (o.dr $ f + g) $ o.dr f + o.dr g := by
  intro n x hx
  unfold dr graphDerivative
  simp [fderiv_add, ContDiffAt.diffAt, (hf n).contDiffAt_open hU hx, (hg n).contDiffAt_open hU hx]
  ring
theorem dz_add :
    Agree U (o.dz $ f + g) $ o.dz f + o.dz g := by
  intro n x hx
  simp [dz, fderiv_add, ContDiffAt.diffAt, (hf n).contDiffAt_open hU hx, (hg n).contDiffAt_open hU hx]
  ring
end
theorem radialDiv_add c
 (hf : SmoothOn U f) (hg : SmoothOn U g) :
    Agree U (o.radialDiv c $ f + g) $ o.radialDiv c f + o.radialDiv c g := by
  intro n x hx
  simp [radialDiv, dr_add hU o hf hg n hx]
  ring
end Operators
structure OperatorBounds (s : StripData D) (o : Operators D) (κ : ℝ) : Prop where
  epsilon_eq : o.epsilon = s.epsilon
  radialProfile : UnweightedClass s 0 fun _ ↦ o.radialProfile
  invRadius : UnweightedClass s 0 o.invRadius
  radialFrequency : BandBound s (-κ) o.radialFrequency
  fastCoefficient : BandBound s 0 o.fastCoefficient
  kappa_nonneg : 0 ≤ κ
  weight_le_one : ∀ x ∈ s.domain, s.zeta x ≤ 1
namespace Class
export WeightedJets (neg sub)
abbrev smul := @WeightedJets.const_smul
variable {f g : Field D} {α β}
theorem coefficient_mul
    (hf : UnweightedClass s α f) (hg : MeanClass s β g) :
    MeanClass s (α + β) (f * g) :=
  hf.coefficient_smul hg
theorem mul_coefficient
    (hf : MeanClass s α f) (hg : UnweightedClass s β g) :
    MeanClass s (α + β) (f * g) := by
  have := hf.mul hg
  aesop
end Class
namespace OperatorBounds
variable {o : Operators D} {κ α : ℝ} (ho : OperatorBounds s o κ) {f : Field D} (hf : MeanClass s α f) (c : ℝ)
include ho
theorem epsilon : BandBound s 1 o.epsilon := by
  rw [ho.epsilon_eq]
  simpa using bandBound_rpow s 1
include hf
theorem dr :
    MeanClass s (α - κ) (o.dr f) :=
  hf.graphDerivative o.eR o.vR ho.radialProfile ho.radialFrequency
    ho.kappa_nonneg
theorem dz :
    MeanClass s (α + 1) $ o.dz f :=
  (hf.directional o.eZ).band_smul ho.epsilon
theorem slowTime :
    MeanClass s (α + 1) $ o.slowTime f :=
  .neg $ (hf.directional o.eT).band_smul ho.epsilon
theorem fastTime :
    MeanClass s α $ o.fastTime f :=
  add_zero α ▸ (hf.directional o.vT).band_smul ho.fastCoefficient
theorem inv_mul :
    MeanClass s α $ o.invRadius * f := by
  simpa using Class.coefficient_mul ho.invRadius hf
theorem radialDiv :
    MeanClass s (α - κ) $ o.radialDiv c f :=
  (ho.dr hf).add $ (ho.inv_mul $ hf.mono_exponent $ sub_le_self α ho.kappa_nonneg).const_smul c
theorem viscosity :
    MeanClass s (α + 1 - 2 * κ) $ o.viscosity c f := by
  have hk := ho.kappa_nonneg
  convert! StripData.Jets.band_smul (((ho.radialDiv (ho.dr hf) 1).add $ (ho.dz $ ho.dz hf).mono_exponent $ by linarith).sub $ (ho.inv_mul $ ho.inv_mul $ hf.mono_exponent $ by linarith).const_smul c) ho.epsilon using 1
  · ring
  ext
  simp [Operators.viscosity, Operators.radialDiv]
end OperatorBounds

theorem OperatorBounds.radialForce_mem {o} {κ α}
    (ho : OperatorBounds s o κ) {u R Z T}
    (hu : MeanClass s α u) (hr : MeanClass s α R) (hz : MeanClass s α Z) (ht : MeanClass s α T) :
    MeanClass s (α - 2 * κ)
      (-(o.transportBalance 1 u R Z - o.invRadius * T - o.viscosity 1 u)) := by
  apply Class.neg $ ((((((ho.slowTime hu).mono_exponent _).add $ (ho.fastTime hu).mono_exponent _).add $ (ho.radialDiv hr 1).mono_exponent _).add $ (ho.dz hz).mono_exponent _).sub $ (ho.inv_mul ht).mono_exponent _).sub $ (ho.viscosity hu 1).mono_exponent _
  all_goals linarith [ho.kappa_nonneg]

@[simp] abbrev crossDelta (b₁ b₂ h10 h20 : Field D) :=
  b₁ * h20 + h10 * b₂ + h10 * h20

@[simp] abbrev diagDelta (b h : Field D) :=
  (2 : ℝ) • (b * h) + h * h

section
variable (o : Operators D) (b m : Triple D) (W : Fin 3 → Fin 3 → Field D)
def thetaRadial :=
  crossDelta b.radial b.angular m.radial m.angular
def thetaAxial :=
  b.axial * m.angular + b.angular * m.axial + m.axial * m.angular
def axialRadial :=
  crossDelta b.radial b.axial m.radial m.axial
def axialAxial :=
  diagDelta b.axial m.axial
def radialRadial :=
  diagDelta b.radial m.radial
def radialAngular :=
  diagDelta b.angular m.angular
def thetaResidual T :=
  o.flux 2 1 m.angular (thetaRadial b m + W 0 1) (thetaAxial b m + W 2 1) T
def axialResidual p T :=
  o.flux 1 0 m.axial (axialRadial b m + W 0 2) (axialAxial b m + W 2 2 + p) T
def gr :=
  -(o.time m.radial + o.radialDiv 1 (radialRadial b m + W 0 0) +
    o.dz (axialRadial b m + W 2 0) -
    o.invRadius * (radialAngular b m + W 1 1) - o.viscosity 1 m.radial)

variable {U : Set D}
private theorem SmoothOn.crossDelta {b c f g : Field D}
    (hb : SmoothOn U b) (hc : SmoothOn U c) (hf : SmoothOn U f) (hg : SmoothOn U g) :
    SmoothOn U (crossDelta b c f g) :=
  ((hb.mul hg).add $ hf.mul hc).add $ hf.mul hg

private theorem SmoothOn.diagDelta {b f : Field D} (hb : SmoothOn U b) (hf : SmoothOn U f) :
    SmoothOn U (diagDelta b f) :=
  ((hb.mul hf).smul 2).add $ hf.mul hf
variable (s)
abbrev BaseBounds :=
  Triple.Holds (UnweightedClass s 1) (UnweightedClass s 0) (UnweightedClass s 0)
abbrev CumulativeBounds :=
  Triple.Holds (MeanClass s (19 / 10)) (MeanClass s (9 / 10)) (MeanClass s (9 / 10))
abbrev IncrementBounds (H : ℝ) :=
  Triple.Holds (MeanClass s (H + 1)) (MeanClass s H) (MeanClass s H)
end
abbrev SmoothTriple (U : Set D) := Triple.All (SmoothOn U)
theorem IncrementBounds.smooth {H b}
    (h : IncrementBounds s H b) : SmoothTriple s.domain b :=
  .mk h.radial.smooth h.angular.smooth h.axial.smooth
namespace SmoothTriple
variable {U : Set D} {b m : Triple D} (hb : SmoothTriple U b) (hm : SmoothTriple U m)
include hb hm
theorem thetaRadial :
    SmoothOn U $ thetaRadial b m :=
  hb.radial.crossDelta hb.angular hm.radial hm.angular
theorem thetaAxial :
    SmoothOn U $ thetaAxial b m := by
  simpa [MeanIncrementBounds.thetaAxial, crossDelta, mul_comm] using hb.axial.crossDelta hb.angular hm.axial hm.angular
theorem axialRadial :
    SmoothOn U $ axialRadial b m :=
  hb.radial.crossDelta hb.axial hm.radial hm.axial
theorem axialAxial :
    SmoothOn U $ axialAxial b m :=
  hb.axial.diagDelta hm.axial
end SmoothTriple

section
variable {o} {κ H : ℝ} {b m h : Triple D} (ho : OperatorBounds s o κ) (hb : BaseBounds s b) (hm : CumulativeBounds s m) (hh : IncrementBounds s H h) (hH : 9 / 10 ≤ H) (W : Fin 3 → Fin 3 → Field D) (hW : ∀ i j, SmoothOn s.domain $ W i j)
theorem BaseBounds.smooth (h : BaseBounds s b) :
    SmoothTriple s.domain b := ⟨h.radial.smooth, h.angular.smooth, h.axial.smooth⟩
theorem CumulativeBounds.smooth
    (h : CumulativeBounds s b) : SmoothTriple s.domain b :=
  .mk h.radial.smooth h.angular.smooth h.axial.smooth
include ho
theorem crossDelta_mem {δ} {b₁ b₂ h10 h20 : Field D}
    (hb1 : UnweightedClass s δ b₁) (hb2 : UnweightedClass s 0 b₂)
    (hh10 : MeanClass s (H + δ) h10) (hh2 : MeanClass s H h20) (hH : 0 ≤ H) :
    MeanClass s (H + δ) (crossDelta b₁ b₂ h10 h20) :=
  ((add_comm δ H ▸ hb1.coefficient_smul hh2).add $ add_zero (H + δ) ▸ Class.mul_coefficient hh10 hb2).add $
    (hh10.bilinear hh2 ho.weight_le_one $ .lsmul ℝ ℝ).mono_exponent $ by linarith

theorem diagDelta_mem {δ} {b h : Field D}
    (hb : UnweightedClass s δ b) (hh : MeanClass s (H + δ) h) (hH : 0 ≤ H) :
    MeanClass s (H + 2 * δ) (diagDelta b h) := by
  apply (((hb.coefficient_smul hh).mono_exponent _).const_smul 2).add $
    (hh.bilinear hh ho.weight_le_one $ .lsmul ℝ ℝ).mono_exponent _
  all_goals linarith

include ho in
theorem meanCrossDelta_mem {β} {m n h k : Field D}
    (hm : MeanClass s β m) (hn : MeanClass s β n)
    (hh : MeanClass s H h) (hk : MeanClass s H k) (hb0 : β ≤ H) :
    MeanClass s (H + β) (crossDelta m n h k) :=
  ((hk.bilinear hm ho.weight_le_one $ .flip $ .lsmul ℝ ℝ).add $
    hh.bilinear hn ho.weight_le_one $ .lsmul ℝ ℝ).add $
    (hh.bilinear hk ho.weight_le_one $ .lsmul ℝ ℝ).mono_exponent $ by linarith

open Operators in
theorem fluxResidual_change_fast_mem k1 k2 T {γ v dv fr fr' dfr fz fz' dfz}
    (hv : MeanClass s γ v) (hdv : MeanClass s H dv)
    (hfr : SmoothOn s.domain fr) (hdfr : MeanClass s (H + 1) dfr)
    (hfz : SmoothOn s.domain fz) (hdfz : MeanClass s H dfz)
    (hr : fr' = fr + dfr) (hz : fz' = fz + dfz) :
    MeanClass s (H + 1 - 2 * κ)
      (o.flux k1 k2 (v + dv) fr' fz' T - o.flux k1 k2 v fr fz T - o.fastTime dv) := by
  subst_vars
  rcases s.isOpen_domain with hU
  apply class_congr (((StripData.Jets.mono_exponent ((ho.slowTime hdv).add $ ho.dz hdfz) ?_).add $
    (ho.radialDiv hdfr k1).mono_exponent ?_).sub $ ho.viscosity hdv k2)
  any_goals linarith [ho.kappa_nonneg]
  intro n x hx
  rcases hU.mem_nhds hx with hn
  rcases o.dr_add hU hv.smooth hdv.smooth n with hdr
  simp [time, slowTime, fastTime, viscosity,
    fderiv_add ((hv.smooth n).contDiffAt hn).diffAt ((hdv.smooth n).contDiffAt hn).diffAt,
    o.radialDiv_add hU k1 hfr hdfr.smooth n hx, o.dz_add hU hfz hdfz.smooth n hx,
    (o.dr_germ $ eventually_of_mem hn hdr).self_of_nhds, o.dr_add hU (ho.dr hv).smooth (ho.dr hdv).smooth n hx,
    (o.dz_germ $ eventually_of_mem hn $ o.dz_add hU hv.smooth hdv.smooth n).self_of_nhds, o.dz_add hU (ho.dz hv).smooth (ho.dz hdv).smooth n hx,
    hdr hx]
  ring
include hb hm
theorem BaseBounds.withMean : BaseBounds s (updated b m) := by
  cases hm
  cases hb
  constructor <;> exact .add ‹_› $ (MemClass.mono_weight ‹_› fun _ ↦ ho.weight_le_one).mono_exponent $ by norm_num
include hh hH
theorem axialFlux_change_mem :
    MeanClass s H (thetaAxial b (updated m h) - thetaAxial b m) ∧
      MeanClass s H (axialAxial b (updated m h) - axialAxial b m) := by
  rcases hb.withMean ho hm with hb'
  have := crossDelta_mem ho hb'.axial hb'.angular (by simpa using hh.axial) hh.angular $ by linarith
  have := diagDelta_mem ho hb'.axial (by simpa using hh.axial) $ by linarith
  simp_all [thetaAxial, axialAxial, updated, two_smul]
  ring_nf at *
  simp_all

include hW
theorem gr_remainder_mem :
    MeanClass s (H + 9 / 10 - 2 * κ)
      (gr o b (updated m h) W - gr o b m W - o.invRadius * ((2 : ℝ) • (b.angular * h.angular))) := by
  have B := hb.withMean ho hm
  obtain ⟨r, t, z⟩ := hh
  refine class_congr ((((ho.inv_mul $ meanCrossDelta_mem ho hm.angular hm.angular t t hH).mono_exponent ?_).sub
    ((fluxResidual_change_fast_mem ho 1 1 0 hm.radial r
      ((hb.smooth.radial.diagDelta hm.smooth.radial).add $ hW 0 0) ((diagDelta_mem ho B.radial r ?_).mono_exponent ?_)
      ((hb.smooth.axialRadial hm.smooth).add $ hW 2 0) (crossDelta_mem ho B.radial B.axial r z ?_)
      rfl rfl).mono_exponent ?_)).sub ((ho.fastTime r).mono_exponent ?_)) ?_
  any_goals linarith [ho.kappa_nonneg]
  intro n x hx
  simp [gr, radialAngular, radialRadial, axialRadial, updated, two_smul]
  ring_nf
theorem gr_change_mem (hk2 : 2 * κ ≤ 9 / 10) :
    MeanClass s H $ gr o b (updated m h) W - gr o b m W := by
  convert ((ho.inv_mul $ hb.angular.coefficient_smul hh.angular).const_smul 2).add $ (gr_remainder_mem ho hb hm hh hH W hW).mono_exponent _ <;> simp
  linarith
theorem thetaResidual_change_fast_mem T :
    MeanClass s (H + 1 - 2 * κ)
      $ thetaResidual o b (updated m h) W T - thetaResidual o b m W T - o.fastTime h.angular :=
  have hb' := hb.withMean ho hm
  fluxResidual_change_fast_mem ho 2 1 T hm.angular hh.angular
    ((hb.smooth.thetaRadial hm.smooth).add $ hW 0 1) (crossDelta_mem ho hb'.radial hb'.angular hh.radial hh.angular $ by linarith)
    ((hb.smooth.thetaAxial hm.smooth).add $ hW 2 1) (axialFlux_change_mem ho hb hm hh hH).1
    (by unfold thetaRadial updated; ring) $ by abel
theorem axialResidual_change_fast_mem p dp T
    (hp : SmoothOn s.domain p) (hdp : MeanClass s H dp) :
    MeanClass s (H + 1 - 2 * κ)
      (axialResidual o b (updated m h) W (p + dp) T - axialResidual o b m W p T - o.fastTime h.axial) :=
  have hb' := hb.withMean ho hm
  fluxResidual_change_fast_mem ho 1 0 T hm.axial hh.axial
    ((hb.smooth.axialRadial hm.smooth).add $ hW 0 2) (crossDelta_mem ho hb'.radial hb'.axial hh.radial hh.axial $ by linarith)
    (((hb.smooth.axialAxial hm.smooth).add $ hW 2 2).add hp)
    ((axialFlux_change_mem ho hb hm hh hH).2.add hdp) (by unfold axialRadial updated; ring) $ by
      ext
      simp
      abel
end
end MeanIncrementBounds

end

noncomputable section
open Filter Function MeasureTheory Set WeightedClasses Finset PressureStream RadialPullback TransportPrimitive
-- === NavierStokes.LinearWaveResidual ===
namespace LinearWaveResidual
open HarmonicCalculus Complex CylindricalResidual
open PhaseCalculus hiding phaseNormal
variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ComplexVector} {p}
theorem _root_.NavierStokes.PeriodizedWaveBounds.along_zero (V : E → E) :
    along V (fun _ ↦ (0 : ℂ)) = fun _ ↦ 0 := by
  unfold along
  simp

theorem _root_.NavierStokes.PeriodizedWaveBounds.linearResidual_zero ε R Vr Vth Vz Vt
    (B : E → ComplexVector) :
    linearResidual ε R Vr Vth Vz Vt B (fun _ ↦ 0) (fun _ ↦ 0) = fun _ ↦ 0 := by
  funext x i
  unfold linearResidual transport gradient cylindricalVectorLaplacian cylindricalLaplacian angularGenerator along
  fin_cases i
  all_goals simp

variable {D} [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem linearResidual_mode_split_at ε κ {R b F G}
    {Vr Vth Vz : D → D} Vf Vs {Φ : D → ℝ} {a : D → ComplexVector}
    {p : D → ℂ} {pth : ℝ} {x : D}
    (hr : SmAt Vr x) (hth : SmAt Vth x) (hz : SmAt Vz x)
    (hPhiq : SmAt Φ x) (ha : ∀ i, SmAt (a · i) x)
    (hR : DfAt R x) (hb : DfAt b x)
    (hF : DfAt F x) (hG : DfAt G x)
    (hRx : R x ≠ 0) (hDr : along Vr R x = 1)
    (hBth : ∀ i, along Vth (base R b F G · i) x = 0)
    (hath : ∀ i, along Vth (a · i) =ᶠ[𝓝 x] fun _ ↦ 0)
    (hPhith : along Vth Φ =ᶠ[𝓝 x] fun _ ↦ pth)
    (hp : DfAt p x) (hpth : along Vth p x = 0) :
    linearResidual ε R Vr Vth Vz (timeDirection ε Vf Vs)
      (complexBase R b F G) (vectorMode κ Φ a) (mode κ Φ p) x = fun i ↦
      (principal ε κ R F G Vr Vth Vz Vf Φ a p x i +
        remainder ε κ R b F G Vr Vth Vz Vf Vs Φ a p x i) * carrier κ Φ x := by
  have := hPhiq.diffAt
  have along_along_mode_at {a V} (ha : SmAt a x) (hV : SmAt V x) : along V (along V $ mode κ Φ a) x =
      (along V (along V a) x +
        2 * phaseFactor κ * along V Φ x * along V a x +
        (phaseFactor κ * along V (along V Φ) x -
          κ ^ 2 * along V Φ x ^ 2) * a x) * carrier κ Φ x := by
    have := ha.diffAt
    have := (contDiffAt_along hV ha).diffAt
    have := (contDiffAt_along hV hPhiq).diffAt
    rw [(along_germ (g := mode κ Φ fun y ↦ along V a y + phaseFactor κ * along V Φ y * a y) (by
        filter_upwards [eventually_differentiableAt hPhiq, eventually_differentiableAt ha] using fun _ ↦ along_mode V κ) V).self_of_nhds,
      along_mode, along_add, along_mul, along_const_mul, along_ofReal]
    grind [phaseFactor, I_sq]
    all_goals unfold DfAt; fun_prop
  ext i
  fin_cases i
  all_goals
    simp [*, linearResidual, vectorMode, along_mode, (ha _).diffAt, cylindricalVectorLaplacian, cylindricalLaplacian, gradient, strippedPressureGradient, vec3_norm_sq,
      principal, remainder, slowTransport, materialPhaseDefect, transport, complexBase, along_ofReal, (hath _).self_of_nhds, -ofReal_mul]
    simp [*, complexBase, base, vectorMode, mode, shear, baseDerivativeRemainder, viscousRemainder, (along_germ hPhith Vth).self_of_nhds, (along_germ (hath _) Vth).self_of_nhds, phaseNormal,
      angularGenerator, along_mul]
    unfold along timeDirection
    simp
    field_simp [hRx]
    ring
theorem materialPhaseDefect_slot_formula ε p pz x0q
    (b F G : SlowPoint → ℝ) q
    (he : ε ≠ 0)
    (hF : DfAt F q.1.1) (hG : DfAt G q.1.1) :
    materialPhaseDefect
      (b ·.1.1) (F ·.1.1) (G ·.1.1)
      (fun _ ↦ eR) (fun _ ↦ eTheta)
      (fun _ ↦ ε • eZ)
      (timeDirection ε (fun _ ↦ eV) $ fun _ ↦ eT)
      (phase ε p pz x0q F G) q =
      b q.1.1 * x0q - q.1.2.2 *
        (b q.1.1 * (p * slowR F q.1.1 + pz * slowR G q.1.1) -
          ε * (p * slowT F q.1.1 + pz * slowT G q.1.1) +
          ε * G q.1.1 * (p * slowZ F q.1.1 + pz * slowZ G q.1.1)) := by
  unfold materialPhaseDefect along timeDirection eR eTheta eZ eV eT slowR slowZ slowT
  simp_all [fderiv_phase_apply, -Prod.smul_mk]
  grind
end LinearWaveResidual
-- === NavierStokes.MeanRankUpdate ===
namespace MeanRankUpdate
open FiveRowRank PhysicalCoordinateBounds Real Pi IntegratedMeanBalances LocalizedMomentRepair Measure
abbrev Debt := FiveRowRank.Debt
variable (ell U : ℝ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {qlo qhi rlo rhi : ℝ} (coord : ℝ) (p : MeanPoint)
def scaleField : Rfn →ₗ[ℝ] Rfn where
  toFun f r := U * f (r / ell)
  map_add' _ _ := funext fun _ ↦ mul_add _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_left_comm _ _ _
def scaleDebt (d : Debt) : Debt :=
  ![U ^ 2 * d 0, ell ^ 3 * U ^ 2 * d 1, ell ^ 2 * U ^ 2 * d 2]
def normalizeDebt : Debt →ₗ[ℝ] Debt where
  toFun d i := d i / (ell ^ (![0, 3, 2] : Fin 3 → ℕ) i * U ^ 2)
  map_add' _ _ := funext fun _ ↦ add_div _ _ _
  map_smul' _ _ := funext fun _ ↦ mul_div_assoc _ _ _
-- Both rank increments are linear in the same debt; only the native kernel changes.
inductive RankChannel | angular | axial
def increment (channel : RankChannel) (lam C a b ell U : ℝ) : Debt →ₗ[ℝ] Rfn :=
  (scaleField ell U).comp ((match channel with
    | .angular => deltaVLinearMap lam C a b
    | .axial => gammaLinearMap lam C a b).comp (normalizeDebt ell U))

def background lam C ell U :=
  scaleField ell U (FiveRowRank.background lam C)
theorem increment_tsupport channel lam C {a b} U {ell}
    (hell : 0 < ell) (hab : a < b) d :
    tsupport (increment channel lam C a b ell U d) ⊆ Ioo (ell * a) (ell * b) := by
  intro r hr
  cases channel <;> grind [lt_mul_inv_iff₀, mul_inv_lt_iff₀, cell_union_subset hab $ repair_tsupport_subset_open (cell_lower_lt_upper hab) $ tsupport_comp_subset_preimage _ (continuous_id.div_const ell) $ tsupport_mul_subset_right hr]
def slowLift (f : ℝ × E → ℝ) : Lift E → ℝ :=
  fun p ↦ f (p.radialCoord, p.slowPair)
abbrev ModelPoint := SlowPoint
def shapedAmplitude (B η : ℝ) := B / (1 + η ^ 2)
def chartQ :=
  qCoord coord $ p.parameter
def chartEta :=
  etaCoord coord $ p.parameter
def chartKernel (g : ModelPoint → ℝ) :=
  (g ∘ inverseCoordinates coord) ∘ parameterProjection
section
variable {coord} (hc : 0 < coord) (hc1 : coord < 1)
include hc hc1
/-- On a bounded inverse chart, all finite jets of a smooth model are uniformly bounded.
The compact box is in the inverse coordinates, where the slope stays positive even near time zero. -/
theorem inverse_comp_jets {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : ModelPoint → V} (hqlo : 0 < qlo) (hg : SmOn g positiveTime) :
    UniformlyBoundedJets (fun _ : Unit ↦
      {p | p ∈ slowPositiveTime ∧ qCoord coord p ∈ Icc qlo qhi ∧ p.1 ∈ Icc rlo rhi})
      (fun _ ↦ g ∘ inverseCoordinates coord) :=
  ⟨by simp, fun _ _ hx ↦ (pullback_contDiffOn hc hc1 hg).contDiffAt_open slowPositiveTime_isOpen hx.1.1, fun m ↦
    (inverse_comp_jet_bound hc hc1 hqlo hg m).imp fun C h ↦ ⟨le_trans zero_le_one h.1, 0, fun _ p ⟨⟨hp, hq, hr⟩, _⟩ ↦ by simpa using h.2 p hp hq hr⟩⟩
theorem chartKernel_jets {κ} (C : JetContext κ MeanPoint) {g : ModelPoint → ℝ}
    (hqlo : 0 < qlo) (hT : ∀ i x, x ∈ C.carrier i → x.parameter ∈ slowPositiveTime)
    (hq : ∀ i x, x ∈ C.carrier i → chartQ coord x ∈ Icc qlo qhi)
    (hR : ∀ i x, x ∈ C.carrier i → x.radialCoord ∈ Icc rlo rhi)
    (hg : SmOn g positiveTime) :
    WeightedJets C (fun _ _ ↦ 1) 0 (fun _ ↦ chartKernel coord g) :=
  (inverse_comp_jets hc hc1 hqlo hg).pull default parameterProjection
    fun i x hx ↦ ⟨hT i x hx, hq i x hx, hR i x hx⟩
end
theorem rank_update_unweightedClass {s : StripData MeanPoint}
    {coord A B lam a b qlo qhi rlo rhi α : ℝ} (hc : 0 < coord) (hc1 : coord < 1)
    (hB : B ≠ 0) (hqlo : 0 < qlo)
    (hT : ∀ p ∈ s.domain, p.parameter ∈ slowPositiveTime)
    (hq : ∀ p ∈ s.domain, chartQ coord p ∈ Icc qlo qhi)
    (hR : ∀ p ∈ s.domain, p.radialCoord ∈ Icc rlo rhi)
    {d} (hd : UnweightedClass s α d) :
    let model (channel : RankChannel) (debt : Debt) (y : ModelPoint) :=
      increment channel lam (shapedAmplitude B (y.2.2 / y.1 ^ PhysicalCoordinateBounds.D coord)) a b
        (sqrt y.1) (y.1 ^ (-A)) debt y.2.1
    let F channel n p := chartKernel coord (model channel (d n p)) p
    UnweightedClass s α (F .angular) ∧ UnweightedClass s α (F .axial) := by
  intro model F
  have h channel : UnweightedClass s α (F channel) := by
    apply MemClass.congr (WeightedJets.sum univ hd.weight_nonneg fun i _ ↦ (chartKernel_jets hc hc1 _ hqlo
      (fun _ x hx ↦ hT x hx.1) (fun _ x hx ↦ hq x hx.1) (fun _ x hx ↦ hR x hx.1) (g := model channel $ single i 1) _).smul_unit (hd.clm $ .proj i))
    intro n p _
    simp [F]
    nth_rw 2 [pi_eq_sum_univ' $ d n p]
    simp [model, chartKernel, mul_comm]
    have := @bump_contDiff
    unfold SmOn model shapedAmplitude increment scaleField normalizeDebt deltaVLinearMap gammaLinearMap repairLinearMap angularDebtLinearMap axialDebtLinearMap repair coefficients Matrix.mulVec
    cases channel
    all_goals
      simp [angularDebt, axialDebt]
      fun_prop (disch := intro y (hy : 0 < y.1); positivity)
  constructor
  all_goals apply h
variable {ell} (hell : 0 < ell)
include hell
theorem integral_rescale {f g : Rfn} {c} (h : ∀ x, f (ell * x) = c * g x) :
    (∫ x, f x) = ell * c * ∫ x, g x := by
  simp [mul_assoc, ← integral_const_mul c, ← h, integral_comp_mul_left, abs_of_pos hell]
  field_simp

/-- Rescaling the radial fiber contributes one length factor from volume and one per power in the moment. -/
theorem moment_rescale {f g c} k
    (h : ∀ r, f (ell * r) = c * g r) :
    moment k f = c * ell ^ (k + 1) * moment k g := by
  unfold moment
  rw [integral_rescale hell fun r ↦ (h r ▸ by ring : _ = c * ell ^ k * (r ^ k * g r))]
  ring
end MeanRankUpdate
-- === NavierStokes.CorrectionState ===
section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
open HarmonicFields MeanIncrementBounds
abbrev ScalarField (D : Type) := MeanIncrementBounds.Field D
namespace CorrectionState
open MeanRankUpdate
section
variable (D)
abbrev Oscillation := ℕ → (D × ℝ) → R3
abbrev OscillatoryScalar := ℕ → (D × ℝ) → ℝ
abbrev MeanVector := ℕ → D → R3
end
structure Context (D : Type) where
  operators : Operators D
  base : Triple D
  virtualTheta : ScalarField D
  virtualAxial : ScalarField D
structure ExcludedErrors (D : Type) where
  base : Oscillation D
  gaussian : Oscillation D
  aliasError : Oscillation D
namespace ExcludedErrors
def zero : ExcludedErrors D := ⟨0, 0, 0⟩
def total (e : ExcludedErrors D) :=
  e.base + e.gaussian + e.aliasError
def add (e f : ExcludedErrors D) : ExcludedErrors D :=
  ⟨e.base + f.base, e.gaussian + f.gaussian, e.aliasError + f.aliasError⟩
end ExcludedErrors
structure State (D : Type) where
  mean : Triple D
  pressure : ScalarField D
  oscillation : Oscillation D
  oscillatoryPressure : OscillatoryScalar D
  errors : ExcludedErrors D
variable (s : State D) (c : Context D) {S : Type}
protected abbrev State.errBase := s.errors.base
protected abbrev State.errGauss := s.errors.gaussian
protected abbrev State.errAlias := s.errors.aliasError
protected abbrev State.meanAng := s.mean.angular
protected abbrev State.meanAx := s.mean.axial
protected abbrev Context.radius {D} (c : Context D) := c.operators.radius
protected abbrev Context.epsilon {D} (c : Context D) := c.operators.epsilon
def angularAverage (f : OscillatoryScalar D) :=
  fun n x ↦ (∫ θ in 0..2 * Real.pi, f n (x, θ)) / (2 * Real.pi)
def bilinearCovariance (u v : Oscillation D) i j :=
  angularAverage $ fun n p ↦ u n p i * v n p j
omit [NormedAddCommGroup D] in
theorem bilinearCovariance_comm (u v : Oscillation D) i j :
    bilinearCovariance u v i j = bilinearCovariance v u j i := by
  unfold bilinearCovariance
  ac_rfl
namespace State
def covariance i j :=
  bilinearCovariance s.oscillation s.oscillation i j
def totalVelocity (c : Context D) :=
  fun n p ↦ ![c.base.radial n p.1 + s.mean.radial n p.1 + s.oscillation n p 0,
    c.base.angular n p.1 + s.meanAng n p.1 + s.oscillation n p 1,
    c.base.axial n p.1 + s.meanAx n p.1 + s.oscillation n p 2]
def totalPressureIncrement : OscillatoryScalar D :=
  fun n p ↦ s.pressure n p.1 + s.oscillatoryPressure n p
def thetaResidual : ScalarField D :=
  MeanIncrementBounds.thetaResidual c.operators c.base s.mean s.covariance c.virtualTheta
def axialResidual : ScalarField D :=
  MeanIncrementBounds.axialResidual c.operators c.base s.mean s.covariance
    s.pressure c.virtualAxial
def gr : ScalarField D :=
  MeanIncrementBounds.gr c.operators c.base s.mean s.covariance
def radialResidual : ScalarField D :=
  c.operators.dr s.pressure - s.gr c
def reducedMeanResidual : MeanVector D :=
  fun n x ↦ ![s.radialResidual c n x, s.thetaResidual c n x, s.axialResidual c n x]
def meanGoodResidual (c : Context D) : MeanVector D :=
  s.reducedMeanResidual c +
    (fun n x i ↦ angularAverage (fun k p ↦ s.errBase k p i) n x) -
    (fun n x i ↦ angularAverage (fun k p ↦ s.errors.total k p i) n x)
def addIncrement (m : Triple D) (p : ScalarField D)
    (u : Oscillation D) (q : OscillatoryScalar D) (e : ExcludedErrors D) : State D where
  mean := updated s.mean m
  pressure := s.pressure + p
  oscillation := s.oscillation + u
  oscillatoryPressure := s.oscillatoryPressure + q
  errors := s.errors.add e
end State
structure HarmonicBlock (D : Type) where
  velocity : ℕ → Fin 3 → Coefficients D
  pressure : ℕ → Coefficients D
  frequency : Nseq
  phase : ℕ → D → ℝ
  angularFrequency : ℕ → ℤ
namespace HarmonicBlock
variable (b : HarmonicBlock D)
def oscillation : Oscillation D :=
  fun n p i ↦ (field (b.velocity n i) (b.frequency n)
    (b.phase n) (b.angularFrequency n) p).re
def oscillatoryPressure : OscillatoryScalar D :=
  fun n p ↦ (field (b.pressure n) (b.frequency n)
    (b.phase n) (b.angularFrequency n) p).re
def BandLimited (N : ℕ) : Prop :=
  (∀ n i, HarmonicFields.BandLimited (b.velocity n i) N) ∧
    ∀ n, HarmonicFields.BandLimited (b.pressure n) N
end HarmonicBlock
structure CumulativeBounds (s : StripData D) (u : State D) : Prop where
  velocity : MeanIncrementBounds.CumulativeBounds s u.mean
  pressure : MeanClass s (9 / 10) u.pressure
structure MeanResidualBounds (s : StripData D) (σ : ℝ) (c : Context D)
    (u : State D) : Prop where
  angular : MeanClass s (1 + σ) fun n x ↦ u.meanGoodResidual c n x 1
  axial : MeanClass s (1 + σ) fun n x ↦ u.meanGoodResidual c n x 2
variable [NormedAddCommGroup S] [NormedSpace ℝ S] (c : Context (Lift S)) (u : State (Lift S))
def radialMoment (k : ℕ) (f : ScalarField $ PressureStream.Lift S) : ScalarField S :=
  fun n p ↦ pressureMass (fun x ↦ x.radialCoord ^ k * f n x) p
def pressureDefect : ScalarField S := radialMoment 0 $ u.gr c
def thetaDefect : ScalarField S :=
  radialMoment 2 $ thetaAxial c.base u.mean + u.covariance 2 1
def axialDefect : ScalarField S :=
  radialMoment 1 (axialAxial c.base u.mean + u.covariance 2 2) -
    (1 / 2 : ℝ) • radialMoment 2 (u.gr c)
def debt : ℕ → S → R3 :=
  fun n x ↦ ![pressureDefect c u n x, thetaDefect c u n x, axialDefect c u n x]
def DefectBounds (s : StripData S) σ c
    u :=
  ∀ i, UnweightedClass s (1 + σ) fun n x ↦ debt c u n x i
structure ReconstructionData where
  exponent : ℝ
  inner : ℝ
  outer : ℝ
  inner_lt_outer : inner < outer
  frequency : Nseq
  radialDirection : Plane
abbrev Lift S := PressureStream.Lift S
variable (r : ReconstructionData) (epsilon fast : Nseq) (axial slowTime : S × Plane) (temporal : Plane)
def graphOperators :
    Operators $ Lift S where
  epsilon := epsilon
  radialFrequency := r.frequency
  fastCoefficient := fast
  radius := fun x ↦ x.radialCoord
  radialProfile := fun x ↦ radialJacobian r.exponent x.radialCoord
  eR := ((1, 0), 0)
  eZ := ((0, axial.1), axial.2)
  eT := ((0, slowTime.1), slowTime.2)
  vR := ((0, 0), r.radialDirection)
  vT := ((0, 0), temporal)
theorem graphOperators_dr (f : ScalarField (Lift S)) n x :
    (graphOperators r epsilon fast axial slowTime temporal).dr f n x =
      graphDr (physicalSpeed r.exponent $ r.frequency n)
        (0, r.radialDirection) (f n) x := by
  unfold Operators.dr graphOperators graphDerivative graphDr radialVector physicalSpeed
  simp [← smul_eq_mul, ← map_smul, ← map_add]
  rw [smul_comm]
structure RankData (S : Type) where
  lambda : ℝ
  inner : ℝ
  outer : ℝ
  length : ℕ → S → ℝ
  velocity : ℕ → S → ℝ
  coefficient : ℕ → S → ℝ
variable (r : RankData S) (c : Context (Lift S)) (u : State (Lift S)) (n : ℕ)
def rankField (channel : RankChannel) (p : ℝ × S) : ℝ :=
  increment channel r.lambda (r.coefficient n p.2) r.inner r.outer
    (r.length n p.2) (r.velocity n p.2) (debt c u n p.2) p.1
def rankAngular := rankField r c u n .angular
def rankDesiredAxial := rankField r c u n .axial
end CorrectionState
open CorrectionState
namespace LiftedMeanResidual

def tripleVector (m : Triple D) (n : ℕ) (x : D) : R3 :=
  ![m.radial n x, m.angular n x, m.axial n x]
def baseLift (c : Context D) (n : ℕ) (p : D × ℝ) : R3 :=
  tripleVector c.base n p.1
def perturbation (u : State D) (n : ℕ) (p : D × ℝ) : R3 :=
  tripleVector u.mean n p.1 + u.oscillation n p
def virtualDivergence (c : Context D) (n : ℕ) (x : D × ℝ) : R3 :=
  ![0, -(c.operators.radialDiv 2 c.virtualTheta n x.1),
    -(c.operators.radialDiv 1 c.virtualAxial n x.1)]
end LiftedMeanResidual

-- === NavierStokes.HarmonicResidual ===
namespace HarmonicResidual
open HarmonicCalculus Complex ContDiffOn Finsupp
variable {N : ℕ} {p : D × ℝ} {V : D → D} {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set D}
variable {c : Coefficients D}
/-- View one band of a harmonic block together with its two excluded sources. -/
abbrev LabelData D :=
  (HarmonicBlock D × ℕ) × (VectorCoefficients D × VectorCoefficients D)

section
variable (d : LabelData D) (g) (B M : D → ComplexVector)
namespace LabelData
protected abbrev frequency := d.1.1.frequency d.1.2
protected abbrev phase := d.1.1.phase d.1.2
protected abbrev angularFrequency := d.1.1.angularFrequency d.1.2
protected abbrev velocity := d.1.1.velocity d.1.2
protected abbrev pressure := d.1.1.pressure d.1.2
protected abbrev gaussian := d.2.1
protected abbrev aliasError := d.2.2
end LabelData
def LabelData.gaussianField : D × ℝ → ComplexVector :=
  vectorField d.2.1 d.frequency d.phase d.angularFrequency
def LabelData.aliasField : D × ℝ → ComplexVector :=
  vectorField d.2.2 d.frequency d.phase d.angularFrequency
abbrev _root_.NavierStokes.CorrectionState.HarmonicBlock.BandSmooth
    (b : HarmonicBlock D) n U :=
  SmOn (b.phase n) U ∧ (∀ i, SmoothCoefficients U (b.velocity n i)) ∧
    SmoothCoefficients U (b.pressure n)

def LabelData.residualCoefficients : VectorCoefficients D :=
  let b := d.1.1
  let n := d.1.2
  fun i ↦ realCoefficients $
    nonlinearResidual g (b.frequency n) (b.phase n) (b.angularFrequency n)
      (constantVector $ B + M) (b.velocity n) (b.pressure n) i - d.2.1 i - d.2.2 i
def LabelData.waveResidualCoefficients : VectorCoefficients D := fun i ↦
  nonconstant $ d.residualCoefficients g B M i
end
theorem LabelData.waveResidualCoefficients_band (d : LabelData D) g B M {E} (hu : ∀ i, BandLimited (d.velocity i) N) (hp : BandLimited d.pressure N) (hg : ∀ i, BandLimited (d.gaussian i) E) (ha : ∀ i, BandLimited (d.aliasError i) E) :
    ∀ i, BandLimited (d.waveResidualCoefficients g B M i) $ max (N + N) E :=
  fun i j ↦
    band_realCoefficients (band_sub (band_sub ((band_nonlinearResidual g _ _ _
        (fun _ ↦ band_constantCoefficient _) hu hp i).mono le_sup_left)
          $ (hg i).mono le_sup_right) $ (ha i).mono le_sup_right) j ∘ @mem_of_mem_erase _ (Classical.decEq _) _ _ _
theorem LabelData.waveResidualCoefficients_smooth {U} (hU : IsOpen U)
    {g} (hg : g.Regular U) B M
    (hB : ∀ i, SmOn (B · i) U)
    (hM : ∀ i, SmOn (M · i) U)
    (d : LabelData D) (hd : d.1.1.BandSmooth d.1.2 U)
    (hgaussian : ∀ i, SmoothCoefficients U $ d.gaussian i)
    (halias : ∀ i, SmoothCoefficients U $ d.aliasError i) :
    ∀ i, SmoothCoefficients U $ d.waveResidualCoefficients g B M i :=
  by
  choose q r t using hd
  cases hg
  refine fun i ↦ (((Frame.CoefficientRules.nonlinear (P := fun _ ↦ SmoothCoefficients U) (N := 0)
    ⟨fun _ _ ↦ contDiffOn_const, ?_, .add, .sub, .mul, ?_, ?_, ?_, (·.angular _), ?_, ?_⟩
    ?_ r t i).sub $ hgaussian i).sub $ halias i).realCoefficients.nonconstant
  all_goals intros
  all_goals apply_rules [SmoothCoefficients.differentiate, smoothCoefficients_constant, ContDiffOn.add, ContDiffOn.inv, ofRealCLM.contDiff.comp_contDiffOn, contDiffOn_const]
@[simp] def _root_.NavierStokes.HarmonicMeanInteraction.tripleField
    (m : Triple D) (n : ℕ) (x : D) : ComplexVector :=
  ![(m.radial n x : ℂ), (m.angular n x : ℂ), (m.axial n x : ℂ)]
section
variable (c : Context D) (s : State D) (n : ℕ)
def contextFrame : Frame D where
  radius := c.operators.radius
  radial := fun x ↦ c.operators.eR +
    (c.operators.radialFrequency n * c.operators.radialProfile x) • c.operators.vR
  axial := fun _ ↦ c.operators.epsilon n • c.operators.eZ
  time := fun _ ↦ c.operators.fastCoefficient n • c.operators.vT - c.operators.epsilon n • c.operators.eT
  viscosity := c.operators.epsilon n
def contextBase := HarmonicMeanInteraction.tripleField c.base n
variable (s : State D) (n : ℕ) in
def stateMean := HarmonicMeanInteraction.tripleField s.mean n
/-- Evaluate the real state directly, using the complex residual only for harmonic coefficients. -/
def stateNonlinearResidual : Oscillation D := fun n x i ↦
  Actual.nonlinearResidual (contextFrame c n).viscosity ((contextFrame c n).radius ·.1)
    (liftDirection (contextFrame c n).radial) angularDirection
    (liftDirection (contextFrame c n).axial) (liftDirection (contextFrame c n).time)
    (LiftedMeanResidual.baseLift c n) (LiftedMeanResidual.perturbation s n)
    (s.totalPressureIncrement n) x i
def stateFullResidual (n : ℕ) (x : D × ℝ) (i : Fin 3) : ℝ :=
  stateNonlinearResidual c s n x i + LiftedMeanResidual.virtualDivergence c n x i + s.errors.base n x i
def stateGoodResidual :
    Oscillation D := stateFullResidual c s - s.errors.total
variable (b : HarmonicBlock D) (gaussian aliasError : BlockCoefficients D)
def ofBlock (n : ℕ) : LabelData D :=
  ⟨⟨{ b with velocity := fun m i ↦ realCoefficients (b.velocity m i),
              pressure := fun m ↦ realCoefficients (b.pressure m) }, n⟩, gaussian n, aliasError n⟩
def residualBlock : HarmonicBlock D := { b with
  velocity := fun n ↦ (ofBlock b gaussian aliasError n).waveResidualCoefficients
    (contextFrame c n) (contextBase c n) $ stateMean s n
  pressure := 0 }
def stateMeanCoefficientValue {ι} (labels : ℕ → Finset ι)
    (blocks : ι → HarmonicBlock D) (gaussian aliasError : ι → BlockCoefficients D)
    (c : Context D) (s : State D) (n : ℕ) (x : D) (i : Fin 3) : ℝ :=
  (nonlinearResidual (contextFrame c n) 0 0 1 (constantVector $ contextBase c n)
    (constantVector $ stateMean s n) (constantCoefficient fun y ↦ (s.pressure n y : ℂ)) i 0 x).re +
    LiftedMeanResidual.virtualDivergence c n (x, 0) i +
      ∑ l ∈ labels n, ((ofBlock (blocks l) (gaussian l) (aliasError l) n).residualCoefficients
        (contextFrame c n) (contextBase c n) (stateMean s n) i 0 x).re
variable (n : ℕ) (i)
theorem residualBlock_conjugate :
    ConjugateSymmetric $ (residualBlock c s b gaussian aliasError).velocity n i := by
  unfold residualBlock LabelData.waveResidualCoefficients LabelData.residualCoefficients
  intro j
  by_cases j = 0
  all_goals simp_all [nonconstant, map_ofNat, add_comm]
theorem residualBlock_zero_mode :
    (residualBlock c s b gaussian aliasError).velocity n i 0 = 0 :=
  erase_same
end
end HarmonicResidual
end
-- === NavierStokes.AxisymmetricResidualGrouping ===
open CorrectionState HarmonicResidual
namespace AxisymmetricResidualGrouping

variable {D : Type}
structure Representation {ι : Type*} (labels : ℕ → Finset ι)
    (blocks : ι → HarmonicBlock D)
    (gaussianCoeffs aliasCoeffs : ι → BlockCoefficients D)
    (s : State D) (axis : MeanVector D) : Prop where
  velocity : ∀ n x i, s.oscillation n x i = ∑ l ∈ labels n, (blocks l).oscillation n x i
  pressure : ∀ n x, s.oscillatoryPressure n x =
    ∑ l ∈ labels n, (blocks l).oscillatoryPressure n x
  gaussian : ∀ n x i, s.errGauss n x i =
    ∑ l ∈ labels n,
      ((ofBlock (blocks l) (gaussianCoeffs l) (aliasCoeffs l) n).gaussianField x i).re
  aliasError : ∀ n x i, s.errAlias n x i =
    (∑ l ∈ labels n,
      ((ofBlock (blocks l) (gaussianCoeffs l) (aliasCoeffs l) n).aliasField x i).re) +
      axis n x.1 i
end AxisymmetricResidualGrouping
-- === NavierStokes.LocalResidualGrouping ===
namespace LocalResidualGrouping
open HarmonicFields HarmonicCalculus Actual AxisymmetricResidualGrouping Complex LiftedMeanResidual LabelData State SmoothLoop
open LinearWaveResidual hiding nonlinearResidual
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {U : Set D} {ι : Type*}

structure ExtractionRegular {ι : Type*} (U : Set D) (c : Context D) (s : State D)
    (labels : ℕ → Finset ι) (blockFamily : ι → HarmonicBlock D)
    (gaussianCoeffs aliasCoeffs : ι → BlockCoefficients D) (n : ℕ) : Prop where
  frame : (contextFrame c n).Regular U
  base : ∀ i, SmOn (contextBase c n · i) U
  mean : ∀ i, SmOn (stateMean s n · i) U
  pressure : SmOn (s.pressure n) U
  blocks : ∀ l ∈ labels n,
    (ofBlock (blockFamily l) (gaussianCoeffs l) (aliasCoeffs l) n).1.1.BandSmooth n U
  disjoint : ∀ l ∈ labels n, ∀ j ∈ labels n, l ≠ j →
    Disjoint (liftDomain U ∩ tsupport ((blockFamily l).oscillation n))
      (liftDomain U ∩ tsupport ((blockFamily j).oscillation n))
  angular_nonzero : ∀ l ∈ labels n, (blockFamily l).angularFrequency n ≠ 0
variable (hU : IsOpen U) {c : Context D} {s : State D} {labels : ℕ → Finset ι}
  {blocks : ι → HarmonicBlock D} {gaussian aliasCoeffs : ι → BlockCoefficients D}
  {axis : MeanVector D} (hrep : Representation labels blocks gaussian aliasCoeffs s axis)
  {n : ℕ} (h : ExtractionRegular U c s labels blocks gaussian aliasCoeffs n)
include hU hrep h
open LabelData State ExcludedErrors ExtractionRegular Representation ContDiffOn in
theorem stateFullResidual_reconstructed {x} (hx : x ∈ liftDomain U) i :
    stateFullResidual c s n x i =
      (∑ l ∈ labels n,
        (residualBlock c s (blocks l) (gaussian l) $ aliasCoeffs l).oscillation n x i) +
      (stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c s n x.1 i - axis n x.1 i) +
      s.errors.total n x i := by
  let data l := ofBlock (blocks l) (gaussian l) (aliasCoeffs l) n
  let u l := let d := data l; vectorField d.velocity d.frequency d.phase d.angularFrequency
  have data_wave l y i : u l y i = (blocks l).oscillation n y i :=
    field_realCoefficients ..
  let wavePressure l := let d := data l; field d.pressure d.frequency d.phase d.angularFrequency
  let g := contextFrame c n
  let Vr := liftDirection g.radial
  let Vz := liftDirection g.axial
  let B := contextBase c n
  let M := stateMean s n
  let p y : ℂ := pressure s n y
  let S := ∑ l ∈ labels n, u l
  rcases frame h with ⟨-, -, hr, hz⟩
  rcases ofRealCLM.contDiff.comp_contDiffOn h.pressure with hp
  have hconst (a : D → ComplexVector) k Φ kp :
      vectorField (constantVector a) k Φ kp = (a ·.1) :=
    by ext; exact field_constant ..
  rcases liftDomain_open hU with hlu
  choose q r t using h.blocks
  have hvel l hl j :
      SmOn (u l · j) _ :=
    field_smoothOn (r l hl j) (q l hl) _ _
  have hpres l hl :
      SmOn (wavePressure l) _ :=
    field_smoothOn (t l hl) (q l hl) _ _
  have he : stateNonlinearResidual c s n x i = re (nonlinearResidual g.viscosity (g.radius ·.1) Vr angularDirection Vz (liftDirection g.time) (realLift (baseLift c n)) (realLift (perturbation s n))
      (ofReal ∘ totalPressureIncrement s n) x i) := by
    fin_cases i <;> simp +zetaDelta [stateNonlinearResidual, LinearWaveResidual.nonlinearResidual, linearResidual_ofReal, LinearWaveResidual.transport, realLift, along_ofReal, angularGenerator, comp_def]
  rw [show realLift _ = (B ·.1) by funext y j; fin_cases j <;> rfl,
    show realLift _ = (M ·.1) + S by
      ext y j; fin_cases j <;> simp +zetaDelta [realLift, perturbation, tripleVector, stateMean, data_wave, velocity hrep],
    show ofReal ∘ totalPressureIncrement s n = (p ·.1) + ∑ l ∈ labels n, wavePressure l by
      ext y; simp +zetaDelta [totalPressureIncrement, pressure hrep, ofBlock, field_realCoefficients, HarmonicBlock.oscillatoryPressure, LabelData.pressure], nonlinearResidual_mean_add (Vth := angularDirection) hlu _ _ _ (liftDirection_smooth hr) contDiffOn_const (liftDirection_smooth hz)] at he
  set res := nonlinearResidual (K := ℂ) _ _ Vr _ Vz _
  have hs b : res b S _ x =
      ∑ l ∈ labels n, res b _ _ x :=
    (congrArg₂ _ (linearResidual_sum hlu _ _ _
      (liftDirection_smooth hr) contDiffOn_const (liftDirection_smooth hz)
      _ hvel hpres hx) (by
        trans ∑ l ∈ labels n, transport (g.radius ·.1) Vr angularDirection Vz (u l) S x
        · ext
          simp +zetaDelta [LinearWaveResidual.transport, sum_mul, sum_div, sum_add_distrib]
        apply sum_congr rfl
        intro l hl
        unfold LinearWaveResidual.transport
        by_cases hxl : x ∈ tsupport ((blocks l).oscillation n)
        · have he : GermEq x S (u l) :=
            ((eventually_all_finset _).2 fun j hj ↦ eventually_imp_distrib_left.2 fun e ↦ (notMem_tsupport_iff_eventuallyEq.mp fun hxj ↦
                (disjoint h j hj l hl e).le_bot ⟨⟨hx, hxj⟩, hx, hxl⟩).mono fun y hy ↦ by simp [data_wave, hy, funext_iff]).mono fun y hy ↦ (Finset.sum_apply ..).trans $ sum_eq_single_of_mem l hl hy
          simp [(along_components_germ he _).self_of_nhds, he.self_of_nhds]
        simp [data_wave, image_eq_zero_of_notMem_tsupport hxl])).trans sum_add_distrib.symm
  rw [hs] at he
  have key B a c Φ hB ha hc hPhi k kp : vectorField (nonlinearResidual g k Φ kp B a c) k Φ kp x i = res _ _ _ x i :=
    (field_add ..).trans $ congrArg₂ _
      (congrFun (field_linearResidual hU g hr hz hB ha hc hPhi k kp hx) i) (by
        fin_cases i <;>
          simp +zetaDelta [HarmonicResidual.transport, LinearWaveResidual.transport, angularGenerator, vectorField, field_mul,
            field_differentiate hU _ hPhi .., field_angularDifferentiate hU _ hPhi .., hx, ha,
            ← zero_sub, div_eq_mul_inv])
  have hm := congrArg re $ key (constantVector B) (constantVector M) (constantCoefficient p) 0
    (smoothCoefficients_constant $ base h ·) (smoothCoefficients_constant $ mean h ·)
    (smoothCoefficients_constant hp) contDiffOn_const 0 1
  simp [vectorField, field, evaluate_over _ {0} fun j hj ↦ by simpa using band_nonlinearResidual (B := constantVector B) (a := constantVector M) g 0 0 1 (fun _ ↦ band_constantCoefficient _) (fun _ ↦ band_constantCoefficient _) (band_constantCoefficient p) i j hj] at hm
  have hsum := sum_congr rfl fun l hl ↦
    congrArg re $ key (constantVector _) _ _ _ (fun i ↦ smoothCoefficients_constant $ (base h i).add $ mean h i) (r l hl) (t l hl) (q l hl) (data l).frequency (data l).angularFrequency
  simp +zetaDelta [stateFullResidual, he, total, hrep.gaussian, aliasError hrep, stateMeanCoefficientValue, virtualDivergence, waveResidualCoefficients, nonconstant_eq_sub, residualBlock, HarmonicBlock.oscillation, ofBlock, hconst, vectorField, residualCoefficients, field_realCoefficients, gaussianField, aliasField, funext (field_constant _ 0 0 1)] at hsum hm ⊢
  linear_combination -hm - hsum
  exacts [(base h · |>.comp contDiffOn_fst Subset.rfl), (mean h · |>.comp contDiffOn_fst Subset.rfl),
    fun j ↦ by simpa +zetaDelta using sum (hvel · · j), hp.comp contDiffOn_fst Subset.rfl,
    sum_fn _ wavePressure ▸ sum hpres, hx]

theorem stateGoodResidual_angularAverage {x} (hx : x ∈ U) i :
    angularAverage (fun m y ↦ stateGoodResidual c s m y i) n x =
      stateMeanCoefficientValue labels blocks gaussian aliasCoeffs c s n x i - axis n x i := by
  have hF b : Continuous fun θ ↦ HarmonicBlock.oscillation b n _ i :=
    continuous_re.comp $ field_angular_continuous _ _ _ _ x
  show realAngularMean _ = _
  simp [stateGoodResidual, stateFullResidual_reconstructed hU hrep h, hx]
  rw [realAngularMean_add (by fun_prop) continuous_const,
    realAngularMean_sum fun _ _ ↦ hF _, sum_eq_zero fun l hl ↦ ?_, zero_add]
  exact angularMean_const _
  exact (realAngularMean_field _ _ _ (h.angular_nonzero l hl) x).trans $ by simp [residualBlock_zero_mode]
end LocalResidualGrouping
end
end NavierStokes
