import NavierStokes.OutgoingCone
import NavierStokes.PhysicalWaveSum
import PDE.JetAlgebra.DiagonalResidual
import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The heat-switch cone

Residual stability of particular waves, similarity homogeneity, slot-grid representatives,
terminal stresses and pressures, and the heat-switch patch histories.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff Topology InnerProductSpace
open Filter Function MeasureTheory Set Real HeatTailEdit OutgoingTail ProblemStatement RadialHeatProfile SimilarityCoordinates SpatialCurl SquaredPartition
namespace PhysicalParticularWave
open CoordinateAlgebra

def ratioPower (Q Qr a : ℝ) := Q ^ a / Qr ^ a

variable (h Q Qr)
def slowPairChange : LinR R2 R2 :=
  (ratioPower Q Qr 1 • ContinuousLinearMap.id ℝ ℝ).prodMap
    (ratioPower Q Qr (D h) • ContinuousLinearMap.id ℝ ℝ)

/-- The band scale acts on the same slow point in the graph and in the modal solve. -/
def parameterChange : LinR SlowPoint SlowPoint :=
  (ratioPower Q Qr (1 / 2) • ContinuousLinearMap.id ℝ ℝ).prodMap $ slowPairChange h Q Qr

@[simp] theorem parameterChange_apply h Q Qr p :
    parameterChange h Q Qr p =
      (ratioPower Q Qr (1 / 2) * p.1,
        (ratioPower Q Qr 1 * p.2.1, ratioPower Q Qr (D h) * p.2.2)) := rfl
end PhysicalParticularWave

-- === NavierStokes.SimilarityHomogeneity ===
namespace SimilarityHomogeneity
open SimilarityProfile PhysicalParticularWave
variable {Q Q' : ℝ}
abbrev D := CoordinateAlgebra.D
theorem forwardScalar_scale {q} (hQ : 0 < Q) (hq : 0 < q) a z :
    forwardScalar a (Q ^ ((1 - a) / 2) * z) (Q * q) =
      Q * forwardScalar a z q := by
  have := rpow_add hQ (1 - a) a
  simp [forwardScalar, mul_rpow hQ.le hq.le, mul_pow, ← rpow_mul_natCast hQ.le] at *
  grind
section
variable {h Q τ z : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hQ : 0 < Q) (htau : 0 < τ)
include hh hh1 hQ htau
theorem coordinateQ_scale_h :
    coordinateQ (2 * h) (Q * τ, Q ^ D h * z) =
      Q * coordinateQ (2 * h) (τ, z) := by
  choose hs1 hs2 using coordinateQ_spec (a := 2 * h) (by linarith) (by linarith) (p := (τ, z)) htau
  refine (eq_coordinateQ (by linarith) (by linarith) (by positivity) (mul_pos hQ hs1) ?_).symm
  simp [← D_eq, forwardScalar_scale hQ hs1, hs2]
theorem coordinateEta_scale_h :
    coordinateEta (2 * h) (Q * τ, Q ^ D h * z) =
      coordinateEta (2 * h) (τ, z) := by
  unfold coordinateEta
  rw [coordinateQ_scale_h hh hh1 hQ htau, mul_rpow hQ.le (coordinateQ_spec (by linarith) (by linarith) htau).1.le, D_eq]
  field_simp
end
def physicalScale h Q (p : PhysicalPoint)
 :=
  (1 - Q * (1 - p.1), (Q * p.2.1, Q ^ D h * p.2.2))
section
variable {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hQ : 0 < Q) {p : PhysicalPoint} (hp : p.1 < 1)
include hh hh1 hQ hp
theorem q_physicalScale :
    q h (physicalScale h Q p) = Q * q h p := by
  unfold q physicalScale
  simp
  exact coordinateQ_scale_h hh hh1 hQ $ sub_pos.mpr hp
theorem inner_physicalScale :
    inner h (physicalScale h Q p) = inner h p := by
  simp only [SimilarityProfile.inner, X, q_physicalScale, *]
  unfold eta physicalScale
  simp [coordinateEta_scale_h hh hh1 hQ $ sub_pos.mpr hp, mul_div_mul_left _ _ hQ.ne']
end
variable (h) (p : SlowPoint)
def chartQ :=
  coordinateQ (2 * h) p.2
def chartEta :=
  coordinateEta (2 * h) p.2
def chartX :=
  coordinateX (2 * h) (p.1 ^ 2 / 2) p.2
def chartInner :=
  (chartX h p, chartEta h p)
variable {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hQ : 0 < Q) (hQ' : 0 < Q') {p : SlowPoint} (hp : 0 < p.2.1)
include hh hh1 hQ hQ' hp
theorem chartQ_transition :
    chartQ h (parameterChange h Q Q' p) = Q / Q' * chartQ h p := by
  simpa [chartQ, ratioPower, div_rpow hQ.le hQ'.le] using coordinateQ_scale_h hh hh1 (div_pos hQ hQ') hp

theorem chartInner_transition :
    chartInner h (parameterChange h Q Q' p) = chartInner h p := by
  simp [ratioPower, ← div_rpow hQ.le hQ'.le]
  have hr := div_pos hQ hQ'
  refine Prod.ext ?_ $ coordinateEta_scale_h hh hh1 hr hp
  unfold chartInner chartX coordinateX
  rw [coordinateQ_scale_h hh hh1 hr hp, mul_pow, ← rpow_mul_natCast hr.le]
  norm_num
  field_simp
end SimilarityHomogeneity
-- === NavierStokes.PrimaryRepresentatives ===
namespace PrimaryRepresentatives
open ChartScales Classical MovingFrameODE PartitionedCovariance
variable {a b : ℝ}
abbrev Label := UnsignedLabel
open SlotColoring
theorem gridBox_distance (hq : q ∈ gridBox n k a) (h0 : q0q ∈ gridBox n k b) :
    ‖q - q0q‖ ≤ (a + b) * nativeSpacing n := by
  simp_all [gridBox, Fin.forall_fin_succ, Prod.norm_def]
  grind
section
variable (K D)
def ActiveLabel :=
  {L : Label // 1 ≤ L.1 ∧ (K ∩ tsupport (nativeMask L.1 L.2)).Nonempty}
def representative (L : ActiveLabel K) :=
  choose L.property.2
theorem physicalMask_nativeMask (L : Label) q x :
    mask D L q x = dyadicMask L.1 q *
      nativeMask L.1 L.2 (unscaleSlow D (Q L.1) x) := rfl
end
theorem grid_mesh_tendsto_zero :
    Tendsto (3 / S · ^ 3) atTop $ 𝓝 0 := by
  simpa [div_eq_mul_inv] using ((tendsto_pow_atTop three_ne_zero).comp PhaseEstimates.chart_S_tendsto_atTop).inv_tendsto_atTop.const_mul 3
variable (F : ℝ) (g T : E2)
def normalDirection := ‖g‖⁻¹ • g
def transverseDirection : E2 :=
  -quarterTurn (normalDirection g)
theorem quarterTurn_transverseDirection :
    quarterTurn (transverseDirection g) = normalDirection g := by
  simp [transverseDirection, quarterTurn_square]
theorem transverseDirection_inner_shear :
    ⟪transverseDirection g, g⟫_ℝ = 0 := by
  unfold transverseDirection normalDirection
  simp [real_inner_comm g, real_inner_smul_right, inner_quarterTurn_self]
def coupling := 2 * F * normalDirection g 0
theorem coupling_eq : coupling F g = 2 * F * g 0 / ‖g‖ := by
  unfold coupling normalDirection
  simp
  ring
def lambda0 :=
  sqrt $ -(coupling F g) * (coupling F g + ‖g‖)
def c0 := lambda0 F g / coupling F g
structure ReferenceCone : Prop where
  frequency_pos : 0 < F
  theta_neg : g 0 < 0
  opening_pos : 0 < 2 * F * g 0 + ‖g‖ ^ 2
def targetRatio :=
  |c0 F g * ⟪T, transverseDirection g⟫_ℝ / ⟪T, normalDirection g⟫_ℝ|
structure TargetCone : Prop where
  inward : ⟪T, normalDirection g⟫_ℝ < 0
  ratio_lt_one : targetRatio F g T < 1
section
variable {g} (hg : g ≠ 0)
include hg
theorem normalDirection_unit : ‖normalDirection g‖ = 1 :=
  NormedSpace.norm_normalize hg
theorem transverseDirection_unit : ‖transverseDirection g‖ = 1 := by
  simp [transverseDirection, quarterTurn_norm, normalDirection_unit hg]
end
section
variable {F g} (h : ReferenceCone F g)
include h
theorem ReferenceCone.shear_ne_zero : g ≠ 0 := by
  rintro rfl
  simpa using h.theta_neg
theorem ReferenceCone.coupling_neg :
    coupling F g < 0 ∧ 0 < -coupling F g * (coupling F g + ‖g‖) := by
  have := norm_pos_iff.mpr h.shear_ne_zero
  rw [coupling_eq]
  constructor
  all_goals field_simp
  all_goals nlinarith [h.opening_pos, mul_pos h.frequency_pos $ neg_pos.2 h.theta_neg]
theorem ReferenceCone.lambda0_pos :
    0 < lambda0 F g :=
  sqrt_pos.mpr h.coupling_neg.2
theorem ReferenceCone.lambda0_sq :
    lambda0 F g ^ 2 = -(coupling F g) * (coupling F g + ‖g‖) :=
  sq_sqrt h.coupling_neg.2.le
theorem ReferenceCone.c0_neg : c0 F g < 0 :=
  div_neg_of_pos_of_neg h.lambda0_pos h.coupling_neg.1
theorem ReferenceCone.lambda0_div_c0 :
    lambda0 F g / c0 F g = 2 * F * normalDirection g 0 :=
  div_div_cancel₀ h.lambda0_pos.ne'
theorem ReferenceCone.lambda0_mul_c0 :
    lambda0 F g * c0 F g = -(2 * F * normalDirection g 0 + ‖g‖) := by
  have := ne_of_lt h.coupling_neg.1
  rw [c0, mul_div_assoc', ← sq, h.lambda0_sq]
  field_simp
  rfl
end
section
variable {X : Type*} [TopologicalSpace X] {K} {F : X → ℝ} {g : X → E2}
section
variable (hg : ContinuousOn g K) (hne : ∀ q ∈ K, g q ≠ 0)
include hg hne
theorem normalDirection_continuousOn : ContinuousOn (normalDirection $ g ·) K := by
  unfold normalDirection
  fun_prop (disch := simp_all)
theorem transverseDirection_continuousOn : ContinuousOn (transverseDirection $ g ·) K := by
  have := normalDirection_continuousOn hg hne
  unfold transverseDirection
  fun_prop
end
variable (hF : ContinuousOn F K) (hg : ContinuousOn g K) (hc : ∀ q ∈ K, ReferenceCone (F q) $ g q)
include hF hg hc
theorem lambda0_continuousOn : ContinuousOn (fun q ↦ lambda0 (F q) $ g q) K ∧ ContinuousOn (fun q ↦ c0 (F q) $ g q) K := by
  have hk := ((continuousOn_const (c := 2)).mul hF).mul $ (PiLp.continuous_apply 2 _ 0).comp_continuousOn $ normalDirection_continuousOn hg fun q hq ↦ (hc q hq).shear_ne_zero
  have hl := (hk.neg.mul $ hk.add hg.norm).sqrt
  use hl, hl.div hk fun q hq ↦ ne_of_lt (hc q hq).coupling_neg.1
end
structure ParameterBounds (M F : ℝ) (g : E2) : Prop where
  frequency : |F| ≤ M
  shear : ‖g‖ ≤ M
  lambda : lambda0 F g ≤ M
  ratio : |c0 F g| ≤ M
  shear_inv : ‖g‖⁻¹ ≤ M
  lambda_inv : (lambda0 F g)⁻¹ ≤ M
  ratio_inv : |c0 F g|⁻¹ ≤ M
theorem compact_parameter_bounds (hK : IsCompact K)
    {F} {g : SlowPoint → E2} (hF : ContinuousOn F K) (hg : ContinuousOn g K)
    (hc : ∀ q ∈ K, ReferenceCone (F q) $ g q) :
    ∃ M, ∀ q ∈ K, ParameterBounds M (F q) $ g q := by
  choose B hB using hK.exists_bound_of_continuousOn $ show ContinuousOn (fun q ↦ let l := lambda0 (F q) $ g q
      let c := c0 (F q) $ g q
      (F q, ‖g q‖, l, c, ‖g q‖⁻¹, l⁻¹, c⁻¹)) K by
      choose hlam hc0 using lambda0_continuousOn hF hg hc
      dsimp
      fun_prop (disch :=
        intro (q : SlowPoint) hq
        have := hc q hq
        simp [this.shear_ne_zero, ne_of_gt this.lambda0_pos, ne_of_lt this.c0_neg])
  use B
  intro q hq
  specialize hB q hq
  simp [abs_of_pos, (hc q hq).lambda0_pos] at hB
  constructor
  all_goals tauto
theorem ParameterBounds.mono {M M' F g}
    (h : ParameterBounds M F g) (hMM' : M ≤ M') : ParameterBounds M' F g := by
  cases h
  constructor
  all_goals linarith

theorem ParameterBounds.positive_lower {M F g}
    (h : ParameterBounds M F g) (hc : ReferenceCone F g) :
    M⁻¹ ≤ ‖g‖ ∧ M⁻¹ ≤ lambda0 F g ∧ M⁻¹ ≤ |c0 F g| :=
  ⟨inv_le_of_inv_le₀ (norm_pos_iff.mpr hc.shear_ne_zero) h.shear_inv,
    inv_le_of_inv_le₀ hc.lambda0_pos h.lambda_inv, inv_le_of_inv_le₀ (abs_pos.mpr hc.c0_neg.ne) h.ratio_inv⟩
section
variable (h a b : ℝ)
def referenceCompact : Set SlowPoint :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ ∃ q ∈ Icc (1 / 2 : ℝ) 2,
    forwardScalar (2 * h) p.2.2 q = p.2.1 ∧
      p.1 ^ 2 / (2 * q) ∈ Icc a b}
def referenceBox : Set SlowPoint :=
  Icc (sqrt a) (2 * sqrt b) ×ˢ (Icc 0 2 ×ˢ Icc (-2) 2)
end
section
variable {h : ℝ} (hh : 0 ≤ h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a ≤ b)
include hh hh1 ha hab
theorem referenceCompact_subset_box : referenceCompact h a b ⊆ referenceBox a b := by
  rintro p ⟨hR, hT, q, ⟨hq1, hq2⟩, he, hX⟩
  have hq0 := lt_of_lt_of_le one_half_pos hq1
  have := rpow_pos_of_pos hq0 $ 2 * h
  have : p.2.2 ^ 2 ≤ 2 := by nlinarith [forwardScalar_factor hq0 (2 * h) p.2.2, (le_trans (rpow_le_rpow hq0.le hq2 $ by linarith) $ rpow_le_self_of_one_le one_le_two $ by linarith : q ^ (1 - 2 * h) ≤ 2)]
  rw [mem_Icc, le_div_iff₀ $ by positivity, div_le_iff₀ $ by positivity] at hX
  unfold forwardScalar at he
  and_intros
  all_goals nlinarith [sqrt_nonneg b, sq_sqrt ha.le, sq_sqrt (lt_of_lt_of_le ha hab).le]
theorem referenceCompact_isCompact : IsCompact $ referenceCompact h a b :=
  (isCompact_Icc.prod $ isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (by
      have := continuous_rpow_const (by linarith : 0 ≤ 2 * h)
      convert isClosedMap_fst_of_compactSpace ({x : SlowPoint × Icc (1 / 2 : ℝ) 2 | 0 ≤ x.1.1} ∩ {x | 0 ≤ x.1.2.1} ∩ {x | forwardScalar (2 * h) x.1.2.2 x.2 = x.1.2.1} ∩ {x | x.1.1 ^ 2 / (2 * x.2) ∈ Icc a b}) $ ((isClosed_le ?_ ?_).inter $ isClosed_le ?_ ?_).inter (isClosed_eq ?_ ?_) |>.inter $ isClosed_Icc.preimage ?_
      all_goals first | fun_prop (disch := grind) | (ext
                                                     simp [referenceCompact]
                                                     aesop) |
        (unfold forwardScalar
         fun_prop)) $ referenceCompact_subset_box hh hh1 ha hab
end
def slopeRatio u := u / sqrt (1 + u ^ 2)
theorem exists_slopeRatio_gt (hr : 0 ≤ r) (hr1 : r < 1) :
    ∃ u, 0 < u ∧ r < slopeRatio u := by
  have := sq_sqrt $ show 0 ≤ 1 + (1 - r)⁻¹ ^ 2 by positivity
  have hu := inv_pos.2 $ sub_pos.2 hr1
  refine ⟨_, hu, ?_⟩
  rw [slopeRatio, lt_div_iff₀ $ by positivity]
  nlinarith [sqrt_nonneg $ 1 + (1 - r)⁻¹ ^ 2, inv_mul_cancel₀ (by linarith : 1 - r ≠ 0)]
theorem compact_diagonal_positive {K : Set SlowPoint} (hK : IsCompact K)
    {f} (hf : ContinuousOn f $ K ×ˢ K)
    (hpos : ∀ q ∈ K, 0 < f (q, q)) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ q0q ∈ K, ∀ q ∈ K, dist q q0q < δ → c ≤ f (q0q, q) := by
  choose m hm hmb using hK.exists_forall_le' (hf.comp (by fun_prop) fun _ hq ↦ ⟨hq, hq⟩) hpos
  choose δ hd2 hb using Metric.uniformContinuousOn_iff.mp
    ((hK.prod hK).uniformContinuousOn_of_continuous hf)
    _ $ half_pos hm
  use δ, m / 2, hd2, half_pos hm
  intro q0q h0q2 q hq hdist
  have := hb (q0q, q) ⟨h0q2, hq⟩ (q0q, q0q) ⟨h0q2, h0q2⟩ $ by simp_all
  grind [dist_eq]
theorem TargetCone.pos_smul {F g T} (h : TargetCone F g T)
 (ha : 0 < a) : TargetCone F g $ a • T := by
  use by
    rw [real_inner_smul_left]
    exact mul_neg_of_pos_of_neg ha h.inward
  convert h.ratio_lt_one using 1
  simp [targetRatio, real_inner_smul_left]
  field_simp
end PrimaryRepresentatives
-- === NavierStokes.PositiveRepresentatives ===
namespace PositiveRepresentatives
open Prod PrimaryRepresentatives SimilarityHomogeneity Classical
variable {q a b : ℝ}
def positiveTime : Set SlowPoint := {p | 0 < p.2.1}
variable (K : Set SlowPoint)
def positivePart := K ∩ positiveTime
def ActiveLabel := PrimaryRepresentatives.ActiveLabel $ positivePart K
def representative (L : ActiveLabel K) :=
  PrimaryRepresentatives.representative (positivePart K) L
theorem positiveTime_open : IsOpen positiveTime :=
  isOpen_lt continuous_const continuous_snd.fst
variable (L : ActiveLabel K)
theorem representative_mem : representative K L ∈ K :=
  (choose_spec L.property.2).1.1
theorem representative_time_pos :
    0 < (representative K L).2.1 :=
  (choose_spec L.property.2).1.2
theorem representative_mem_tsupport :
    representative K L ∈ tsupport (nativeMask L.val.1 L.val.2) :=
  (choose_spec L.property.2).2
theorem representative_enlarged_distance
    {p} (hp : p ∈ gridBox L.val.1 L.val.2 2) :
    ‖p - representative K L‖ ≤ 3 / ChartScales.S L.val.1 ^ 3 :=
  le_of_le_of_eq (gridBox_distance hp $ nativeMask_tsupport_subset L.property.1 _ $ representative_mem_tsupport K L) $ by
    rw [nativeSpacing]
    ring
theorem physicalMask_has_positive_representative {h} L (hL : 1 ≤ L.1) {x : SlowPoint} (hq : 0 < q) (hR : 0 ≤ x.1) (hT : 0 < x.2.1) (he : forwardScalar (2 * h) x.2.2 q = x.2.1) (hX : x.1 ^ 2 / (2 * q) ∈ Icc a b) (hm : PartitionedCovariance.mask (CoordinateAlgebra.D h) L q x ≠ 0) :
    ∃ A : ActiveLabel $ referenceCompact h a b, A.val = L := open ChartScales SlotColoring in by
  have hQ := Q_pos L.1
  simp [physicalMask_nativeMask, ← mem_support, dyadicMask_support, integerQ_nat] at hm
  use ⟨L, hL, _, ⟨?_, div_pos hT hQ⟩, subset_closure hm.2⟩
  have hs := forwardScalar_scale hQ (div_pos hq hQ) (2 * h) $ x.2.2 / Q L.1 ^ D h
  rw [SimilarityProfile.D_eq, mul_div_cancel₀ _ $ by positivity, mul_div_cancel₀ _ hQ.ne'] at hs
  use by positivity, by positivity, q / Q L.1, ⟨(le_div_iff₀ hQ).mpr $ by grind, (div_le_iff₀ hQ).mpr hm.1.2.le⟩, by grind
  grind
section
variable (h) (p : SlowPoint)
def stableDomain : Set SlowPoint :=
  {p | 0 < p.1 ∧ p.2 ∈ stableTarget (2 * h)}
end
section
variable {h : ℝ}
theorem stableQ_spec (hp : p ∈ stableDomain h) :
    0 < chartQ h p ∧ forwardScalar (2 * h) p.2.2 (chartQ h p) = p.2.1 :=
  coordinateQ_stable_spec hp.2
theorem stableQ_smoothAt (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (hp : p ∈ stableDomain h) :
    SmAt (chartQ h) p :=
  ((stableInverse_smoothAt (by linarith) (by linarith) hp.2).comp p contDiffAt_snd).fst
theorem stableInner_smoothAt (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2) (hp : p ∈ stableDomain h) :
    SmAt (chartInner h) p := by
  have := stableQ_smoothAt hh hh1 hp
  have := (stableQ_spec hp).1
  unfold SmAt chartInner chartX chartEta coordinateX coordinateEta chartQ at *
  fun_prop (disch := positivity)

variable (hh : 0 ≤ h) (hh1 : h < 1 / 2)
include hh hh1
theorem reference_source (hp : p ∈ referenceCompact h a b) : p.2 ∈ stableTarget (2 * h) ∧ chartQ h p ∈ Icc (1 / 2) 2 ∧ chartX h p ∈ Icc a b := by
  rcases hp with ⟨_, hT, rho, hrho, he, hX⟩
  have hq := lt_of_lt_of_le one_half_pos hrho.1
  have hs : (rho, p.2.2) ∈ stableSource (2 * h) :=
    ⟨hq, scalarSlope_pos_of_nonneg (by linarith) (by linarith) hq (he ▸ hT)⟩
  have := congrArg fst $ stableInverse_forwardMap (by linarith) (by linarith) hs
  use ⟨_, hs, Prod.ext he rfl⟩
  unfold forwardMap chartX chartQ coordinateX coordinateQ at *
  grind
variable (ha : 0 < a) (hab : a ≤ b)
include ha hab
theorem referenceCompact_subset_stableDomain :
    referenceCompact h a b ⊆ stableDomain h := fun p hp ↦
  ⟨lt_of_lt_of_le (sqrt_pos.mpr ha) (referenceCompact_subset_box hh hh1 ha hab hp).1.1, (reference_source hh hh1 hp).1⟩
end
variable (n) (k : SlotColoring.Grid)
def openGrid : Set SlowPoint :=
  let s := nativeSpacing n
  Ioo (s * k 0 - 3 * s) (s * k 0 + 3 * s) ×ˢ
    (Ioo (s * k 1 - 3 * s) (s * k 1 + 3 * s) ×ˢ
      Ioo (s * k 2 - 3 * s) (s * k 2 + 3 * s))
def positiveCell :=
  openGrid n k ∩ positiveTime
theorem enlarged_positive_subset_cell {n} (hn : 1 ≤ n) k :
    gridBox n k 2 ∩ positiveTime ⊆ positiveCell n k := fun p hp ↦ ⟨by
  have := nativeSpacing_pos hn
  simp_all [gridBox, Fin.forall_fin_succ, abs_le]
  and_intros
  all_goals linarith, hp.2⟩
def cellBound b := max (2 * sqrt b + 1) 3
theorem exists_positive_reference_charts {h} (hh : 0 < h) (hh1 : h < 1 / 2) (ha : 0 < a) (hab : a ≤ b) :
    ∃ N, ∀ L : ActiveLabel (referenceCompact h a b), N ≤ L.val.1 →
      ∀ p ∈ positiveCell L.val.1 L.val.2,
        0 < p.1 ∧ sqrt a / 2 ≤ p.1 ∧ ‖p‖ ≤ cellBound b ∧ 0 < p.2.1 ∧
          chartQ h p ∈ Ioo (1 / 4) 4 ∧
          chartX h p ∈ Ioo (a / 2) (2 * b) := by
  have hh0 := le_of_lt hh
  choose r hr hsub using (referenceCompact_isCompact hh0 hh1 ha hab).exists_cthickening_subset_open
    ((ContinuousOn.isOpen_inter_preimage (continuousOn_of_forall_continuousAt fun p hp ↦ (stableQ_smoothAt hh0 hh1.le hp).continuousAt.prodMk (stableInner_smoothAt hh0 hh1.le hp).fst.continuousAt) ((isOpen_lt continuous_const continuous_fst).inter $ (stableTarget_open $ 2 * h).preimage continuous_snd) $ isOpen_Ioo.prod isOpen_Ioo).inter $ isOpen_Ioo.prod $ isOpen_Iio.prod isOpen_Ioo)
    fun p hp ↦ by
      have := (reference_source hh0 hh1 hp).2
      have := referenceCompact_subset_box hh0 hh1 ha hab hp
      have := sqrt_pos.mpr ha
      refine (⟨⟨referenceCompact_subset_stableDomain hh0 hh1 ha hab hp, ?_⟩, ?_⟩ :
        p ∈ (stableDomain h ∩ {p | chartQ h p ∈ Ioo (1 / 4) 4 ∧ chartX h p ∈ Ioo (a / 2) (2 * b)}) ∩
          Ioo (sqrt a / 2) (2 * sqrt b + 1) ×ˢ (Iio 3 ×ˢ Ioo (-3) 3))
      all_goals grind [referenceBox]
  choose N hN using eventually_atTop.mp $ (tendsto_order.1 grid_mesh_tendsto_zero).2 (3 * r / 4) $ by positivity
  use N
  intro L hL p ⟨hp1, hp2⟩
  have := hsub $ Metric.mem_cthickening_of_dist_le p _ r _ (representative_mem _ L) $
    le_trans (gridBox_distance (a := 3) (by
      simp_all [openGrid, gridBox, Fin.forall_fin_succ]
      grind) $ nativeMask_tsupport_subset L.property.1 _ $ representative_mem_tsupport _ L) $ by
      simp_all [nativeSpacing]
      grind
  unfold chartInner positiveTime stableDomain cellBound at *
  simp_all [norm_def]
  grind
end PositiveRepresentatives
-- === NavierStokes.TerminalStress ===
namespace TerminalStress
open FlatCutoff
open SimilarityProfile hiding L PhysicalProfile
open AxisymmetricResidual hiding partialT
open AxisymmetricFields (profilePoint)
open CoordinateAlgebra (L xTime)
variable {c : ℝ} {g : ℝ → ℝ} {t z h a : ℝ}
section
variable (K f R : Rfn) (r : ℝ)
def viscousResidual :=
  -K r * (deriv (deriv f) r + deriv f r / r) - 2 * deriv K r * deriv f r
def correction :=
  (r * K r - r ^ 2 * deriv K r) * deriv f r
def backwardStress :=
  (∫ u in Ioi r, u ^ 2 * R u) / r ^ 2
end
def heatAmplitude C a t r :=
  C * radialProfile a (1 - t) r
theorem heatAmplitude_pos (hC : 0 < C) (ha : 1 < a) (ht : t < 1) (hr : 0 < r) :
    0 < heatAmplitude C a t r := mul_pos hC $ mul_pos (by positivity) $ profile_pos ha $ by positivity
variable {p : PhysicalPoint}
abbrev PhysicalProfile := SimilarityProfile.PhysicalProfile
def radiusPoint (t r z : ℝ) : PhysicalPoint := (t, (r ^ 2 / 2, z))
def radialSlice (G : PhysicalProfile) t z r :=
  G $ radiusPoint t r z
theorem radiusPoint_contDiff : ContDiffAt ℝ n (radiusPoint t · z) r := by
  unfold radiusPoint
  fun_prop
def physicalHeat C a (p : PhysicalPoint) :=
  C * spatialProfile a (1 - p.1) p.2.1
theorem physicalHeat_contDiffAt C (ha : 1 < a) (ht : p.1 < 1) (hs : 0 < p.2.1) : SmAt (physicalHeat C a) p := by
  have : SmAt (profile a) $ 2 * (1 - p.1) / p.2.1 := (profile_contDiffOn ha).contDiffAt $ Ici_mem_nhds $ by positivity
  unfold SmAt physicalHeat spatialProfile
  fun_prop (disch := positivity)
variable {G : PhysicalProfile} {r}
theorem radialSlice_hasDerivAt (hG : DfAt G $ radiusPoint t r z) :
    HasDerivAt (radialSlice G t z) (r * partialS G (radiusPoint t r z)) r := by
  apply (hG.hasFDerivAt.comp_hasDerivAt r $ (hasDerivAt_const r t).prodMk $ (radiusSquared_hasDerivAt r).prodMk $ hasDerivAt_const r z).congr_deriv
  unfold partialS
  simpa using (fderiv ℝ G _).map_smul r (0, (1, 0))

theorem radialSlice_second (hG : ContDiffAt ℝ 2 G $ radiusPoint t r z) :
    deriv (deriv $ radialSlice G t z) r =
      partialS G (radiusPoint t r z) + r ^ 2 * partialS (partialS G) (radiusPoint t r z) := (((hasDerivAt_id r).mul $ radialSlice_hasDerivAt $ ((hG.fderiv_right $ by norm_num).clm_apply contDiffAt_const).differentiableAt one_ne_zero).congr_of_eventuallyEq $ by
      filter_upwards [radiusPoint_contDiff.continuousAt (n := 0) |>.eventually $ hG.eventually $ by norm_num] with u hu
      exact (radialSlice_hasDerivAt $ hu.differentiableAt two_ne_zero).deriv).deriv.trans $ by
        unfold radialSlice partialS
        grind
section
variable (C h : ℝ) (f : Rfn) (p : PhysicalPoint)
def flattening :=
  f $ log $ X h p
def swirlCoefficient :=
  physicalHeat C (1 + h) p * flattening h f p / sqrt (2 * p.2.1)
def radialFlattening t z := radialSlice (flattening h f) t z
def radialViscous t z := viscousResidual (heatAmplitude C (1 + h) t) (radialFlattening h f t z)
def timeDenominator t z :=
  q h (t, (0, z)) * L h (eta h (t, (0, z)))
def timeResidual t z r :=
  heatAmplitude C (1 + h) t r * deriv f (log $ X h $ radiusPoint t r z) /
    timeDenominator h t z
def leadingResidual t r z :=
  timeResidual C h f t z r + radialViscous C h f t z r
variable (F : PhysicalProfile) (p : PhysicalPoint)
def canonicalPressure :=
  -∫ s in Ioi p.2.1, F (p.1, (s, p.2.2)) ^ 2
def residualCoefficient :=
  partialT F p - 2 * p.2.1 * partialS (partialS F) p - 4 * partialS F p - partialZ (partialZ F) p
theorem pureSwirl_navierStokesResidual {F P x} (hF : ContDiffAt ℝ 2 F $ profilePoint t x) (hP : DfAt P $ profilePoint t x) :
    navierStokesResidual
      (velocity (fun _ ↦ 0) F fun _ ↦ 0) (pressure P) t x =
      pack
        (x 0 * (partialS P (profilePoint t x) - F (profilePoint t x) ^ 2) -
          x 1 * residualCoefficient F (profilePoint t x))
        (x 1 * (partialS P (profilePoint t x) - F (profilePoint t x) ^ 2) +
          x 0 * residualCoefficient F (profilePoint t x))
        (partialZ P $ profilePoint t x) := by
  rw [LocalAxisymmetricResidual.navierStokesResidual_velocity contDiffAt_const hF contDiffAt_const hP]
  unfold residualRadial residualAngular residualAxial advectionRadial advectionAngular advectionAxial laplaceWeighted laplaceScalar residualCoefficient partialT partialS partialZ
  simp
  ring_nf
theorem leadingResidual_eq_time_add t r z :
    leadingResidual C h f t r z = timeResidual C h f t z r + radialViscous C h f t z r := rfl
def terminalStress t z r :=
  backwardStress (leadingResidual C h f t · z) r
end
section
variable (C) {r : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1)
include hh hh1 ht
omit ht in
theorem flattening_contDiffAt (ht : p.1 < 1) (hs : 0 < p.2.1) {f}
    (hf : ContDiffAt ℝ 2 f $ log $ X h p) :
    ContDiffAt ℝ 2 (flattening h f) p := hf.comp p $ ((inner_smoothAt hh hh1 ht).fst.log (div_pos hs $ q_pos hh hh1 ht).ne').of_le $ by simp
theorem logX_radial_tendsto :
    Tendsto (log $ X h $ radiusPoint t · z) atTop atTop := tendsto_log_atTop.comp $ Tendsto.atTop_div_const (q_pos hh hh1 (p := (t, (0, z))) ht) $ Tendsto.atTop_div_const two_pos $ tendsto_pow_atTop two_ne_zero
variable (z) in
theorem radial_flattening_plateau (hf : f =ᶠ[atTop] fun _ ↦ c) :
    radialFlattening h f t z =ᶠ[atTop] fun _ ↦ c :=
  (logX_radial_tendsto hh hh1 ht).eventually hf
variable (hr : 0 < r) {f : Rfn}
include hr
omit hh1 in
theorem heatAmplitude_contDiffAt : SmAt (heatAmplitude C (1 + h) t) r :=
  ((physicalHeat_contDiffAt C (lt_add_of_pos_right 1 hh) (p := radiusPoint t r 0) ht $ half_pos $ pow_pos hr 2).comp r radiusPoint_contDiff :)
variable (z) in
theorem flattening_radial_hasDerivAt
    (hf : DfAt f $ log $ X h $ radiusPoint t r z) :
    HasDerivAt (radialFlattening h f t z)
      (2 * deriv f (log $ X h $ radiusPoint t r z) / r) r := by
  have := q_pos hh hh1 (p := radiusPoint t r z) ht
  apply (hf.hasDerivAt.comp r $ ((radiusSquared_hasDerivAt r).div_const
          $ q h $ radiusPoint t r z).log $ by positivity).congr_deriv
  field_simp
theorem logX_radial_contDiffAt :
    SmAt (log $ X h $ radiusPoint t · z) r := by
  have := q_pos hh hh1 (p := radiusPoint t r z) ht
  dsimp only [SmAt, X, q, radiusPoint] at *
  fun_prop (disch := positivity)
variable (hf : ContDiffAt ℝ 2 f $ log $ X h $ radiusPoint t r z)
include hf
theorem terminal_radial_residual :
    deriv (fun u ↦ heatAmplitude C (1 + h) u r * flattening h f (radiusPoint u r z)) t -
      (deriv (deriv fun u ↦ heatAmplitude C (1 + h) t u * radialFlattening h f t z u) r +
        deriv (fun u ↦ heatAmplitude C (1 + h) t u * radialFlattening h f t z u) r / r -
        heatAmplitude C (1 + h) t r * radialFlattening h f t z r / r ^ 2) =
      leadingResidual C h f t r z := by
  have ha := lt_add_of_pos_right 1 hh
  have ht' := sub_pos.mpr ht
  have hs := half_pos $ pow_pos hr 2
  have hX : 0 < X h (radiusPoint t r z) := div_pos hs $ q_pos hh hh1 ht
  have hft := (hf.differentiableAt two_ne_zero).hasDerivAt.comp t $ (X_hasDerivAt_time hh hh1 (p := radiusPoint t r z) ht).log hX.ne'
  have hfr : ContDiffAt ℝ 2 (radialSlice _ t z) r :=
    (flattening_contDiffAt hh hh1 ht hs hf).comp r radiusPoint_contDiff
  have hKr := (heatAmplitude_contDiffAt C hh ht hr).of_le (m := 2) $ by simp
  have hd := ((radialProfile_hasDerivAt_time ha ht' hr).comp_const_sub 1 t).const_mul C
  have := (radialProfile_hasDerivAt_time ha ht' hr).deriv ▸ radial_heat_equation ha ht' hr
  have hmul := iteratedDeriv_fun_mul hKr hfr
  simp [iteratedDeriv_succ, Finset.sum_range_succ] at hmul
  erw [deriv_fun_mul hd.differentiableAt hft.differentiableAt, hmul, deriv_fun_mul (hKr.differentiableAt two_ne_zero) $ hfr.differentiableAt two_ne_zero, hd.deriv, hft.deriv]
  unfold leadingResidual timeResidual
  rw [show timeDenominator h t z = q h (radiusPoint t r z) * L h (eta h (radiusPoint t r z)) from rfl,
    mul_div_assoc]
  unfold radialViscous viscousResidual heatAmplitude xTime
  simp [radialFlattening, radialSlice, flattening, radiusPoint, iteratedDeriv_succ] at *
  grind
theorem swirlCoefficient_leading_residual :
    r * (partialT (swirlCoefficient C h f) (radiusPoint t r z) -
      2 * (radiusPoint t r z).2.1 * partialS (partialS $ swirlCoefficient C h f) (radiusPoint t r z) -
        4 * partialS (swirlCoefficient C h f) (radiusPoint t r z)) = leadingResidual C h f t r z := by
  have hs := half_pos $ pow_pos hr 2
  have hF : ContDiffAt ℝ 2 (swirlCoefficient C h f) _ := (((physicalHeat_contDiffAt C (by linarith) ht hs).of_le $ by simp).mul $ flattening_contDiffAt hh hh1 ht hs hf).div ((contDiffAt_const.mul contDiffAt_snd.fst).sqrt $ by positivity) $ by positivity
  have amp t u (hu : 0 < u) : u * swirlCoefficient C h f (radiusPoint t u z) = heatAmplitude C (1 + h) t u * flattening h f (radiusPoint t u z) := by
    unfold swirlCoefficient physicalHeat radiusPoint heatAmplitude radialProfile
    rw [mul_div_cancel₀ _ two_ne_zero, sqrt_sq hu.le]
    field_simp
  have he : _ =ᶠ[𝓝 r] _ :=
    eventually_of_mem (Ioi_mem_nhds hr) $ amp t
  have e1 := hF.differentiableAt two_ne_zero
  have hFs := hF.comp r radiusPoint_contDiff
  have hmul := iteratedDeriv_fun_mul (contDiffAt_id (𝕜 := ℝ) (x := r) (n := 2)) hFs
  simp [iteratedDeriv_succ, Finset.sum_range_succ] at hmul
  refine Eq.trans ?_ $ terminal_radial_residual C hh hh1 ht hr hf
  erw [← funext fun u ↦ amp u r hr, ← he.deriv.deriv_eq, ← he.deriv_eq, ((partialT_hasDerivAt _ _ e1).const_mul r).deriv, hmul, ((hasDerivAt_id r).mul $ (hFs.differentiableAt two_ne_zero).hasDerivAt).deriv, radialSlice_second hF, (radialSlice_hasDerivAt e1).deriv, ← amp t r hr]
  unfold radiusPoint
  grind
end
theorem deriv_zero_after_plateau (hplateau : ∀ x, Y ≤ x → g x = c) (hy : Y < y) : deriv g y = 0 := by
  simpa using EventuallyEq.deriv_eq (eventually_of_mem (Ici_mem_nhds hy) hplateau)
theorem deriv_eventually_zero_of_eventually_const (hg : g =ᶠ[atTop] fun _ ↦ c) : deriv g =ᶠ[atTop] fun _ ↦ 0 :=
  let ⟨_, hR⟩ := eventually_atTop.1 hg
  (eventually_gt_atTop _).mono fun _ ↦ deriv_zero_after_plateau hR
variable (d : TailData) (δ)
def taperDenominator :=
  edge 1 (1 - δ / 2) + edge 4 δ
theorem taperDenominator_pos : 0 < taperDenominator δ := by
  unfold taperDenominator edge
  grind [exp_pos]
def taperFactor := (taperDenominator δ)⁻¹
theorem taperFactor_contDiff : Sm taperFactor :=
  (((edge_contDiff one_pos).comp (by fun_prop)).add (edge_contDiff four_pos)).inv
    (ne_of_gt $ taperDenominator_pos ·)
theorem taperFactor_pos : 0 < taperFactor δ := inv_pos.mpr $ taperDenominator_pos δ
theorem tailShape_deficit :
    1 - tailShape d (3 - δ) = d.rho * edge 4 δ * taperFactor δ := by
  have := ne_of_gt $ taperDenominator_pos δ
  unfold tailShape OutgoingSchedule.sigma taperFactor taperDenominator at *
  simp [show (3 - δ - 1) / 2 = 1 - δ / 2 by ring,
    (show edge 1 (δ / 2) = edge 4 δ by grind [edge])]
  grind
def taperSlopeFactor :=
  d.rho * (8 * taperFactor δ + δ ^ 3 * deriv taperFactor δ)
@[fun_prop] theorem taperSlopeFactor_contDiff : ContDiff ℝ ∞ $ taperSlopeFactor d := by
  have := taperFactor_contDiff
  unfold taperSlopeFactor
  fun_prop
theorem tailShapeDeriv_factorization :
    tailShapeDeriv d (3 - δ) =
      edge 4 δ / δ ^ 3 * taperSlopeFactor d δ := by
  rw [(show HasDerivAt (fun u ↦ d.rho * (edge 4 u * taperFactor u)) (tailShapeDeriv d $ 3 - δ) δ by simpa [← tailShape_deficit, ← mul_assoc] using ((tailShape_hasDerivAt d $ 3 - δ).comp_const_sub 3 δ).const_sub 1).unique $ ((polynomialEdge_one 4 ▸ polynomialEdge_hasDerivAt four_pos 1 δ).mul $ (taperFactor_contDiff.diff δ).hasDerivAt).const_mul d.rho]
  unfold taperSlopeFactor
  by_cases hdq : δ = 0
  simp_all
  unfold polynomialEdge derivativePolynomial
  simp
  grind
end TerminalStress
-- === NavierStokes.TerminalPressure ===
namespace TerminalPressure
open CoordinateAlgebra HeatProfileExtension ProfileHistories SimilarityProfile TerminalStress
variable {Y R} {g : Rfn} {r t z} (C h : ℝ)
def amplitudeExponent := 1 / 2 + h
def pressureWeight (v : ℝ) :=
  v ^ (-2 * amplitudeExponent h - 1)
def heatDensity ν v :=
  pressureWeight h v * profile (1 + h) (2 * ν / v) ^ 2
def heatPressureFactor ν :=
  ∫ v in Ioi 1, heatDensity h ν v
def heatIntegral (φ ψ : Rfn) (p : R2) :=
  ∫ v in Ioi 1, heatDensity h p.1 v * (φ (p.2 + log v) * ψ (p.2 + log v))
theorem integral_tail_eq_interval (hB : a ≤ B) (hg : ∀ v, B < v → g v = 0) : (∫ v in Ioi a, g v) = ∫ v in a..B, g v := by
  rw [intervalIntegral.integral_of_le hB, ← Ioc_union_Ioi_eq_Ioi hB]
  exact integral_union_eq_left_of_forall measurableSet_Ioi hg
section
variable {h} (hh : 0 < h)
include hh
open ExtendedHeatDebts in
theorem heatPressureFactor_contDiffOn :
    SmOn (heatPressureFactor h) $ Ici 0 :=
  have hi : IntegrableOn (pressureWeight h) _ := integrableOn_Ioi_rpow_of_lt (by
    unfold amplitudeExponent
    linarith) zero_lt_one
  let J n ν v := pressureWeight h v * editJet true h (exp $ -1) n ν v
  have hm n ν : AEStronglyMeasurable (J n ν) (volume.restrict $ Ioi 1) := (((continuousOn_id.rpow_const fun v hv ↦ .inl hv.ne').mul $ editJet_continuousOn_X hh (exp_pos _) true n ν).mono $ Ioi_subset_Ioi zero_le_one).aestronglyMeasurable measurableSet_Ioi
  have hb := fun n L _ ↦ ⟨_, hi.mul_const $ editBound true h L n, ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 1 < v) ν hν ↦
    norm_mul_le_of_le (norm_of_nonneg $ by
      unfold pressureWeight
      positivity).le $ le_trans (le_mul_of_one_le_right (abs_nonneg _) hv.le) $ (le_div_iff₀ $ by linarith).1 $ editJet_bound hh hv.le hν true n⟩
  ((contDiff_integral_chain (.of_forall fun v n ν ↦ (editJet_hasDerivAt hh _ v true n ν).const_mul $ pressureWeight h v) hm hb).add contDiff_const).contDiffOn.congr fun ν hν ↦ (setIntegral_congr_fun measurableSet_Ioi fun v (hv : 1 < v) ↦ by
    simp [heatDensity, editJet, squareCorrectionJet_zero, multiplier, switch_one $ show 3 / 10 ≤ log (v / exp (-1)) by rw [log_div (by positivity) $ by positivity, log_exp]
                                                                                                                       linarith [log_nonneg hv.le], scaledProfile_eq_profile (lt_trans one_pos hv) hν]
    ring).trans $ integral_add (chain_integrable hm hb 0 ν) hi
theorem heatDensity_integrable (hnu : 0 < ν) (ha : 0 < a) :
    IntegrableOn (heatDensity h ν) $ Ioi a :=
  (integrableOn_Ioi_rpow_of_lt (by
    unfold amplitudeExponent
    linarith) ha).mul_bdd
    (((((profile_contDiffOn $ by linarith).continuousOn.comp (continuousOn_const.div continuousOn_id fun v hv ↦ hv.ne') fun v hv ↦ div_nonneg (mul_nonneg zero_le_two hnu.le) hv.le).pow 2).mono $ Ioi_subset_Ioi ha.le).aestronglyMeasurable measurableSet_Ioi) $ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have := lt_trans ha hv
    simpa using pow_le_one₀ (profile_pos (by linarith) $ by positivity).le $ profile_le_one (by linarith) $ by positivity
end
variable (p : PhysicalPoint)
def pressureCoordinates :=
  ((1 - p.1) / p.2.1, log $ X h p)
def logScaleDerivative :=
  qAxial (q h p) h (eta h p) /
    q h p
theorem two_amp : -2 * amplitudeExponent h = spatialExponent (1 + h) + spatialExponent (1 + h) := by
  unfold amplitudeExponent spatialExponent
  ring
section
variable {h} {p : PhysicalPoint} {f : Rfn}
theorem swirlCoefficient_sq_integrable
 (hh : 0 < h)
    (ht : p.1 < 1) (hs : 0 < p.2.1) (hf : Continuous f)
    (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    IntegrableOn (fun s ↦ swirlCoefficient C h f (p.1, (s, p.2.2)) ^ 2)
      $ Ioi p.2.1 :=
  IntegrableOn.congr_fun (((heatDensity_integrable hh (sub_pos.2 ht) hs).mul_bdd ((hf.measurable.comp $ measurable_log.comp $ measurable_id.div_const $ q h p).pow_const 2).aestronglyMeasurable $ ae_of_all _ fun _ ↦ by simpa using pow_le_one₀ (hb _).1 (hb _).2).const_mul $ C ^ 2 / 2) (fun s hs' ↦ by
    have := lt_trans hs hs'
    unfold swirlCoefficient physicalHeat spatialProfile flattening heatDensity pressureWeight
    rw [div_pow, sq_sqrt $ by positivity, two_amp, rpow_sub_one this.ne', rpow_add this]
    unfold X q
    grind) measurableSet_Ioi
variable (hq : 0 < q h p)
include hq
theorem logScaleDerivative_eq :
    logScaleDerivative h p = 2 * eta h p /
      (q h p ^ CoordinateAlgebra.D h * CoordinateAlgebra.L h (eta h p)) := by
  unfold logScaleDerivative qAxial
  grind
variable (hs : 0 < p.2.1)
include hs
theorem heat_scale {G : Rfn} c (hG : ∀ s > 0, G s = c * (physicalHeat C (1 + h) (p.1, (s, p.2.2)) ^ 2 * φ (log $ s / q h p) * ψ (log $ s / q h p) / s)) :
    ∫ s in Ioi p.2.1, G s = c * C ^ 2 * p.2.1 ^ (-2 * amplitudeExponent h) * heatIntegral h φ ψ (pressureCoordinates h p) := by
  nth_rw 1 [← mul_one p.2.1]
  rw [← integral_comp_mul_left_Ioi' G 1 hs, heatIntegral, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  beta_reduce
  have : 0 < v := lt_trans zero_lt_one hv
  rw [hG _ $ mul_pos hs this, mul_div_right_comm p.2.1 v, log_mul (by positivity) this.ne']
  unfold physicalHeat spatialProfile heatDensity pressureWeight pressureCoordinates X
  rw [mul_rpow hs.le this.le, two_amp, rpow_sub_one this.ne', rpow_add hs, rpow_add this]
  field_simp
theorem canonicalPressure_eq :
    canonicalPressure (swirlCoefficient C h f) p =
      -(C ^ 2 / 2) * p.2.1 ^ (-2 * amplitudeExponent h) *
        heatIntegral h f f (pressureCoordinates h p) := by
  rw [canonicalPressure, heat_scale C hq hs (1 / 2) fun s hs ↦ by
    unfold swirlCoefficient flattening X q
    rw [div_pow, sq_sqrt (mul_pos two_pos hs).le]
    ring]
  ring
end
def axialPressureIntegral (f : Rfn)
    (p : PhysicalPoint) :=
  ∫ s in Ioi p.2.1, physicalHeat C (1 + h) (p.1, (s, p.2.2)) ^ 2 *
    f (log $ s / q h p) *
    deriv f (log $ s / q h p) / s
section
variable {h} {f : Rfn} {p : PhysicalPoint} (hh : 0 < h) (hh1 : h < 1 / 2) (ht : p.1 < 1) (hs : 0 < p.2.1)
include hh hh1 ht hs
theorem logX_hasDerivAt_z :
    HasDerivAt (fun z ↦ log $ X h (p.1, (p.2.1, z)))
      (-logScaleDerivative h p) p.2.2 := by
  have hq := q_pos hh hh1 ht
  apply (((hasDerivAt_const _ _).fun_div (q_hasDerivAt_z hh hh1 ht) hq.ne').log $ by positivity).congr_deriv
  unfold logScaleDerivative
  grind
variable (hf : Sm f) (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hplateau : ∀ y, Y ≤ y → f y = 1)
include hf hb hplateau
omit hh1 ht hs in
open SmoothParameterIntegral in
theorem taperedPressureFactor_smooth p (hnu : 0 < p.1) :
    SmAt (heatIntegral h f f) p ∧ HasDerivAt (fun y ↦ heatIntegral h f f (p.1, y))
      (2 * heatIntegral h f (deriv f) p) p.2 := by
  change ℝ → ℝ at f
  let B := exp $ |Y - p.2| + 1
  have hB : 1 ≤ B := one_le_exp $ by positivity
  have hy : Y < p.2 + log B := by
    simp [B]
    grind
  have hs : IsOpen {p : R2 | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  let K := fun (q : R2) v ↦ heatDensity h q.1 v * (1 - f (q.2 + log v) ^ 2)
  have hG q (hq : 0 < q.1) v (hv : v ∈ Icc 1 B) : SmAt (uncurry K) (q, v) := by
    have : SmAt (profile $ 1 + h) $ 2 * q.1 / v := (profile_contDiffOn $ by linarith).contDiffAt $ Ici_mem_nhds $ by
      have := hv.1
      positivity
    unfold SmAt K heatDensity pressureWeight
    fun_prop (disch := grind)
  have he : heatIntegral h f f =ᶠ[𝓝 p] fun q ↦ heatPressureFactor h q.1 - ∫ v in 1..B, K q v := by
    filter_upwards [continuousAt_fst.eventually $ Ioi_mem_nhds hnu, (continuousAt_snd.add_const _).eventually $ Ioi_mem_nhds hy] with q hq hq2
    have I := heatDensity_integrable hh hq zero_lt_one
    rw [heatIntegral, ← integral_tail_eq_interval hB fun v hv ↦ by simp [K, hplateau _ $ le_trans hq2.le $ add_le_add_right (log_le_log (by positivity) hv.le) _], heatPressureFactor, ← integral_sub]
    simp [K]
    ring_nf
    exact I
    exact I.mul_bdd (by fun_prop) (c := 1) $ ae_of_all _ fun v ↦ by
      have := hb $ q.2 + log v
      simp [abs_le]
      constructor
      all_goals nlinarith
  use ((((heatPressureFactor_contDiffOn hh).contDiffAt $ Ici_mem_nhds hnu).comp p contDiffAt_fst).sub ((contDiffOn_intervalIntegral_of_smoothAt hs hB hG).contDiffAt (hs.mem_nhds hnu))).congr_of_eventuallyEq he
  suffices hd : HasDerivAt (fun y ↦ ∫ v in 1..B, K (p.1, y) v)
      (-(2 * heatIntegral h f (deriv f) p)) p.2 by
    simpa [comp_def] using (hd.const_sub $ heatPressureFactor h p.1).congr_of_eventuallyEq
      (he.comp_tendsto $ tendsto_const_nhds.prodMk_nhds tendsto_id)
  rw [heatIntegral, integral_tail_eq_interval hB fun v hv ↦ by
    simp [deriv_zero_after_plateau hplateau $ hy.trans $ add_lt_add_right (log_lt_log (by positivity) hv) _]]
  simp_rw [intervalIntegral.integral_of_le hB, ← integral_Icc_eq_integral_Ioc,
    ← integral_const_mul, ← integral_neg]
  apply hasDerivAt_setIntegral isOpen_univ isCompact_Icc measurableSet_Icc Subset.rfl
    (fun y _ v hv ↦ (hG (p.1, y) hnu v hv).comp (y, v)
      (contDiffAt_const.prodMk contDiffAt_fst |>.prodMk contDiffAt_snd)) trivial
  intro v _
  convert! ((((hf.diff _).hasDerivAt.comp_add_const p.2 $ log v).pow 2).const_sub 1).const_mul
    (heatDensity h p.1 v) using 1
  ring
theorem canonicalPressure_contDiffAt :
    SmAt (canonicalPressure $ swirlCoefficient C h f) p :=
  ((contDiffAt_const.mul $ contDiffAt_snd.fst.rpow_const_of_ne hs.ne').mul $ (taperedPressureFactor_smooth hh hf hb hplateau _ $ div_pos (sub_pos.mpr ht) hs).1.comp p $ ((contDiffAt_const.sub contDiffAt_fst).div contDiffAt_snd.fst hs.ne').prodMk $ (inner_smoothAt hh hh1 ht).fst.log (div_pos hs $ q_pos hh hh1 ht).ne').congr_of_eventuallyEq $ by
      filter_upwards [continuousAt_fst.eventually $ Iio_mem_nhds ht,
        continuousAt_snd.fst.eventually $ Ioi_mem_nhds hs] with q hqt hqs using canonicalPressure_eq C (q_pos hh hh1 hqt) hqs
theorem canonicalPressure_partialZ :
    partialZ (canonicalPressure
      $ swirlCoefficient C h f) p =
      logScaleDerivative h p * axialPressureIntegral C h f p := by
  rw [axialPressureIntegral, heat_scale C (q_pos hh hh1 ht) hs 1 fun s _ ↦ (one_mul _).symm]
  apply ((canonicalPressure_contDiffAt C hh hh1 ht hs hf hb hplateau).diffAt.hasFDerivAt.comp_hasDerivAt _ $ (hasDerivAt_const _ p.1).prodMk $ (hasDerivAt_const _ p.2.1).prodMk $ hasDerivAt_id p.2.2).unique ((((taperedPressureFactor_smooth hh hf hb hplateau (pressureCoordinates h p) $ by
    unfold pressureCoordinates
    positivity).2.comp p.2.2 $ logX_hasDerivAt_z hh hh1 ht hs).const_mul $ -(C ^ 2 / 2) * p.2.1 ^ (-2 * amplitudeExponent h)).congr_of_eventuallyEq $ .of_forall fun z ↦ canonicalPressure_eq C (q_pos hh hh1 ht) hs) |>.trans
  ring
end
theorem spatialHeat_antitoneOn (ha : 1 < a) (hnu : 0 < ν) :
    AntitoneOn (spatialProfile a ν) $ Ioi 0 :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0) (HasDerivAt.continuousOn fun v ↦ spatialProfile_hasDerivAt_s ha hnu) (fun v hv ↦ (spatialProfile_hasDerivAt_s ha hnu $ interior_subset hv).hasDerivWithinAt) fun v hv ↦
    have : 0 < v := interior_subset hv
    have hz : 0 ≤ 2 * ν / v := by positivity
    mul_nonpos_of_nonneg_of_nonpos (by positivity) $ by
      unfold spatialExponent
      linarith [profile_pos ha hz, profile_logSlope_lt ha hz]
variable (d y0 y)
def outgoingTaper :=
  tailShape d $ y - y0
theorem outgoingTaper_contDiff :
    Sm $ outgoingTaper d y0 :=
  (tailShape_contDiff d).comp $ contDiff_id.sub contDiff_const
theorem outgoingTaper_deriv :
    deriv (outgoingTaper d y0) y = tailShapeDeriv d (y - y0) :=
  ((tailShape_hasDerivAt d $ y - y0).comp_sub_const y y0).deriv
theorem outgoingTaper_bounds :
    0 ≤ outgoingTaper d y0 y ∧ outgoingTaper d y0 y ≤ 1 :=
  ⟨le_of_lt $ tailShape_pos d, (tailShape_bounds d _).2⟩
theorem outgoingTaper_deriv_nonneg :
    0 ≤ deriv (outgoingTaper d y0) y :=
  outgoingTaper_deriv d y0 y ▸ tailShapeDeriv_nonneg d _
theorem outgoingTaper_plateau (hy : y0 + 3 ≤ y) :
    outgoingTaper d y0 y = 1 := tailShape_late d $ by linarith
theorem integrableOn_Ioi_of_eventually_zero (hr : 0 < r) (hg : ContinuousOn g $ Ioi 0) (hz : g =ᶠ[atTop] fun _ ↦ 0) :
    IntegrableOn g $ Ioi r := by
  choose b hb using eventually_atTop.1 hz
  exact (hg.mono fun u (hu : u ∈ Icc r b) ↦ lt_of_lt_of_le hr hu.1).integrableOn_Icc.of_forall_sdiff_eq_zero measurableSet_Ioi fun u hu ↦ hb u $ by grind
def axialBackwardStress f t z r :=
  (∫ s in Ioi $ r ^ 2 / 2, partialZ (canonicalPressure
    $ swirlCoefficient C h f) (t, (s, z))) / r
section
variable {C h} {f : ℝ → ℝ} (hC : 0 < C) (hh : 0 < h) (hh1 : h < 1 / 2) (ht : t < 1) (hr : 0 < r) (hrR : r ≤ R) (hf : Sm f) (hb : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hmono : ∀ y, 0 ≤ deriv f y) (hplateau : ∀ y, Y ≤ y → f y = 1) (hR : Y ≤ log (X h $ radiusPoint t R z))
include hh hh1 ht hr hf hplateau
variable (z C) in
theorem terminal_forcing_integrable :
    IntegrableOn (fun u ↦ u ^ 2 * radialViscous C h f t z u) (Ioi r) ∧
    IntegrableOn (correction (heatAmplitude C (1 + h) t)
      $ radialFlattening h f t z) (Ioi r) ∧
    IntegrableOn (fun u ↦ u ^ 2 * timeResidual C h f t z u) (Ioi r) := by
  unfold timeResidual radialViscous viscousResidual correction
  have hfp := (eventually_ge_atTop Y).mono hplateau
  have hgp' := deriv_eventually_zero_of_eventually_const $ radial_flattening_plateau z hh hh1 ht hfp
  have := hf.continuous_deriv $ by simp
  refine ⟨?_, ?_, ?_⟩
  all_goals apply integrableOn_Ioi_of_eventually_zero hr
  all_goals try
    intro u hu
    have := heatAmplitude_contDiffAt C hh ht hu
    have := this.derivWithin (m := 0) $ by simp
    have hlog := logX_radial_contDiffAt (z := z) hh hh1 ht hu
    have : SmAt (deriv $ radialFlattening h f t z) u := (hf.contDiffAt.comp u hlog).derivWithin $ by simp
    have := this.derivWithin (m := 0) $ by simp
    have := hlog.continuousAt
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := grind)
  all_goals
    filter_upwards [hgp', deriv_eventually_zero_of_eventually_const hgp', (logX_radial_tendsto (z := z) hh hh1 ht).eventually $ deriv_eventually_zero_of_eventually_const hfp] with u hu hu' hu''
    grind
theorem terminalStress_formula :
    terminalStress C h f t z r =
      heatAmplitude C (1 + h) t r * deriv (radialFlattening h f t z) r +
        ((∫ u in Ioi r, u ^ 2 * timeResidual C h f t z u) +
          ∫ u in Ioi r, correction (heatAmplitude C (1 + h) t)
            (radialFlattening h f t z) u) / r ^ 2 := by
  choose hv hc hT using terminal_forcing_integrable z C hh hh1 ht hr hf hplateau
  let K := heatAmplitude C (1 + h) t
  let F := radialFlattening h f t z
  have hd u (hu : u ∈ Ici r) :
      HasDerivAt (fun u ↦ u ^ 2 * K u * deriv F u)
        (correction K F u - u ^ 2 * radialViscous C h f t z u) u := by
    have hu' := hr.trans_le hu
    have hF : SmAt F u := hf.contDiffAt.comp u (logX_radial_contDiffAt hh hh1 ht hu')
    refine (((hasDerivAt_pow 2 u).fun_mul (heatAmplitude_contDiffAt C hh ht hu').diffAt.hasDerivAt).fun_mul
      ((hF.derivWithin (by simp)).diffAt.hasDerivAt)).congr_deriv ?_
    simp [correction, radialViscous, viscousResidual]
    grind
  have := integral_sub' hc hv ▸ integral_Ioi_of_hasDerivAt_of_tendsto' hd (hc.sub hv)
    (tendsto_nhds_of_eventually_eq (x := 0) $
      (deriv_eventually_zero_of_eventually_const $ radial_flattening_plateau z hh hh1 ht $
        (eventually_ge_atTop Y).mono hplateau).mono fun u hu ↦ by grind)
  simp_rw [terminalStress, backwardStress, leadingResidual, mul_add]
  rw [integral_add hT hv]
  field_simp
  linarith
include hC hrR hmono hR
theorem terminalStress_ge_mass :
    r * heatAmplitude C (1 + h) t R / (2 * timeDenominator h t z) *
      (1 - f (log $ X h $ radiusPoint t r z)) ≤
        terminalStress C h f t z r := by
  let K := heatAmplitude C (1 + h) t
  have ha := lt_add_of_pos_right 1 hh
  have hK u (hu : 0 < u) := heatAmplitude_pos hC ha ht hu
  have hA : AntitoneOn K (Ioi 0) := fun x (hx : 0 < x) y (hy : 0 < y) hxy ↦
    mul_le_mul_of_nonneg_left
      (spatialHeat_antitoneOn ha (sub_pos.2 ht) (by positivity : 0 < x ^ 2 / 2)
        (by positivity : 0 < y ^ 2 / 2) (by gcongr)) hC.le
  have hlim := tendsto_nhds_of_eventually_eq (radial_flattening_plateau z hh hh1 ht $ (eventually_ge_atTop Y).mono hplateau)
  have hg' u (hu : 0 < u) := flattening_radial_hasDerivAt z hh hh1 ht hu $ hf.diff _
  have hinc u (hu : r ≤ u) := (hg' u $ by linarith).deriv ▸ div_nonneg (mul_nonneg zero_le_two $ hmono _) $ by linarith
  choose i1 i2 i3 using terminal_forcing_integrable z C hh hh1 ht hr hf hplateau
  have hd u (hu : u ∈ Ici r) := (hg' u $ lt_of_lt_of_le hr hu).differentiableAt.hasDerivAt
  have hfi := integrableOn_Ioi_deriv_of_nonneg' hd (fun u hu ↦ hinc u hu.le) hlim
  have hq := q_pos hh hh1 (p := (t, (0, z))) ht
  have : 0 < timeDenominator h t z := mul_pos hq $ L_pos hh hh1 ht
  have hR0 := lt_of_lt_of_le hr hrR
  have hc := setIntegral_mono_on (hfi.const_mul $ r ^ 3 * K R / (2 * timeDenominator h t z)) i3 measurableSet_Ioi fun u (hu : r < u) ↦ by
    have hu0 := lt_trans hr hu
    rw [(hg' u hu0).deriv]
    by_cases huR : u ≤ R
    have := hK R hR0
    have := hmono $ log $ X h $ radiusPoint t u z
    have : r ^ 3 * K R ≤ u ^ 3 * K u := by
      bound
    unfold timeResidual
    field_simp
    nlinarith
    simp [timeResidual, deriv_zero_after_plateau (y := log $ X h $ radiusPoint t u z) hplateau $ lt_of_le_of_lt hR $ log_lt_log (div_pos (half_pos $ pow_pos hR0 2) hq) $ div_lt_div_of_pos_right (by unfold radiusPoint; nlinarith) hq]
  rw [integral_const_mul, integral_Ioi_of_hasDerivAt_of_tendsto' hd hfi hlim] at hc
  rw [terminalStress_formula hh hh1 ht hr hf hplateau]
  refine le_of_eq_of_le ?_ $ le_add_of_nonneg_of_le (mul_nonneg (hK r hr).le $ hinc r le_rfl) $ div_le_div_of_nonneg_right (le_trans hc $ le_add_of_nonneg_right $ setIntegral_nonneg measurableSet_Ioi fun u hu ↦ mul_nonneg (by nlinarith [le_of_eq_of_le (derivWithin_of_isOpen isOpen_Ioi $ lt_trans hr hu).symm hA.derivWithin_nonpos, hK u $ lt_trans hr hu, lt_trans hr hu]) $ hinc u hu.le) $ sq_nonneg r
  dsimp [radialFlattening, radialSlice, flattening, K]
  field_simp
include hb in
theorem axialBackwardStress_bound :
    IntegrableOn (fun s ↦ partialZ (canonicalPressure
      $ swirlCoefficient C h f) (t, (s, z))) (Ioi $ r ^ 2 / 2) ∧
    |axialBackwardStress C h f t z r| ≤ (R ^ 2 - r ^ 2) / (2 * r) *
      |logScaleDerivative h (radiusPoint t r z)| *
      heatAmplitude C (1 + h) t r ^ 2 *
      (1 - f (log $ X h $ radiusPoint t r z)) := by
  let p := radiusPoint t r z
  let g := fun s ↦ partialZ (canonicalPressure $ swirlCoefficient C h f) (t, (s, z))
  have ha := half_pos $ pow_pos hr 2
  have ha1 := lt_add_of_pos_right 1 hh
  have hS : r ^ 2 / 2 ≤ R ^ 2 / 2 := by nlinarith
  have hq : 0 < q h p := q_pos hh hh1 ht
  have key s (hs : r ^ 2 / 2 ≤ s) : ‖g s‖ ≤ |logScaleDerivative h p| * physicalHeat C (1 + h) p ^ 2 * (1 - f (log $ s / q h p)) := by
    have hs0 := lt_of_lt_of_le ha hs
    have hd u (hu : u ∈ Ici s) : HasDerivAt (f $ log $ · / q h p) (deriv f (log $ u / q h p) / u) u := by
      convert! (hf.diff _).hasDerivAt.comp u (((hasDerivAt_id' u).div_const _).log (div_pos (lt_of_lt_of_le hs0 hu) hq).ne') using 1
      field_simp
    have hdpos u (hu : u ∈ Ioi s) := div_nonneg (hmono $ log $ u / q h p) $ le_of_lt $ lt_trans hs0 hu
    have hg := tendsto_nhds_of_eventually_eq $ (tendsto_log_atTop.comp $ tendsto_id.atTop_div_const hq).eventually $ (eventually_ge_atTop Y).mono hplateau
    rw [show g s = _ from canonicalPressure_partialZ C hh hh1 ht hs0 hf hb hplateau, norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ $ norm_nonneg _
    rw [axialPressureIntegral, show q h (t, (s, z)) = q h p from rfl, ← integral_Ioi_of_hasDerivAt_of_nonneg' hd hdpos hg, ← integral_const_mul]
    refine norm_integral_le_of_norm_le ((integrableOn_Ioi_deriv_of_nonneg' hd hdpos hg).const_mul _) $ ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
    have hu0 := lt_trans hs0 hu
    have : 0 ≤ spatialProfile (1 + h) (1 - t) u := mul_nonneg (by positivity) $ le_of_lt $ profile_pos ha1 $ by positivity
    have := spatialHeat_antitoneOn ha1 (sub_pos.2 ht) ha hu0 $ le_trans hs hu.le
    have := hmono $ log $ u / q h p
    choose h1 h2 using hb $ log $ u / q h p
    rw [norm_of_nonneg $ by positivity, mul_div_assoc]
    gcongr
    exact le_trans (mul_le_of_le_one_right (sq_nonneg _) h2) $ by
      unfold physicalHeat p radiusPoint
      gcongr
  have hzero s (hs : R ^ 2 / 2 < s) : g s = 0 := by
    simpa [hplateau (log $ s / q h p) $ le_trans hR $ log_le_log (div_pos (lt_of_lt_of_le ha hS) hq) $ div_le_div_of_nonneg_right hs.le hq.le] using key s $ le_trans hS hs.le
  use integrableOn_Ioi_of_eventually_zero ha (continuousOn_of_forall_continuousAt fun s hs ↦ by
    have := (canonicalPressure_contDiffAt C (p := (t, (s, z))) hh hh1 ht hs hf hb hplateau).continuousAt_fderiv nofun
    unfold partialZ
    fun_prop) $ (eventually_gt_atTop _).mono hzero
  rw [axialBackwardStress, abs_div, abs_of_pos hr, integral_tail_eq_interval hS hzero, div_le_iff₀ hr]
  refine le_of_le_of_eq (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ have hs := by grind
    le_trans (key s hs) $ mul_le_mul_of_nonneg_left (sub_le_sub_left (monotone_of_deriv_nonneg hf.diff hmono $ log_le_log (div_pos ha hq) $ div_le_div_of_nonneg_right hs hq.le) 1) $ by positivity) ?_
  rw [abs_of_nonneg $ sub_nonneg.mpr hS]
  unfold heatAmplitude physicalHeat radialProfile X p radiusPoint
  field_simp
end
variable (d : TailData)
def releasedNormalization (K : ℝ) :=
  outgoingAmplitude d * K ^ amplitudeExponent d.h
theorem releasedNormalization_pos (hK : 0 < K) :
    0 < releasedNormalization d K :=
  mul_pos (outgoingAmplitude_pos d) $ by positivity
theorem outgoingTaper_lt_one {y0 y} (hy : y < y0 + 3) :
    outgoingTaper d y0 y < 1 := by
  have := tailShape_deficit d $ y0 + 3 - y
  have := mul_pos (mul_pos d.rho_pos $ FlatCutoff.edge_pos 4 $ sub_pos.2 hy)
    $ taperFactor_pos $ y0 + 3 - y
  unfold outgoingTaper
  grind
theorem released_terminal_tilt {K y0 t z r R Λ}
    (hK : 0 < K) (hh4 : d.h ≤ 1 / 4) (ht : t < 1) (hr : 0 < r) (hrR : r ≤ R)
    (hLam : 1 ≤ Λ) (hRLam : R ^ 2 ≤ Λ * r ^ 2)
    (hX : K ≤ X d.h (radiusPoint t r z))
    (hR : y0 + 3 ≤ log (X d.h $ radiusPoint t R z))
    (hinside : log (X d.h $ radiusPoint t r z) < y0 + 3) :
    0 < terminalStress (releasedNormalization d K) d.h (outgoingTaper d y0) t z r ∧
    |axialBackwardStress (releasedNormalization d K) d.h (outgoingTaper d y0) t z r| /
      terminalStress (releasedNormalization d K) d.h (outgoingTaper d y0) t z r ≤
        16 * Λ * (Λ - 1) * finalAngular d (d.releaseStart, 0) * d.h ^ 4 := by
  let h := d.h
  have hC := releasedNormalization_pos d hK
  have hh := d.h_pos
  have hh1 := d.h_lt_half
  have ha1 := lt_add_of_pos_right 1 hh
  let p := radiusPoint t r z
  let q := q h p
  let Kr := heatAmplitude (releasedNormalization d K) (1 + h) t r
  let E := 1 - outgoingTaper d y0 (log $ X h p)
  let b := Λ ^ (-amplitudeExponent h)
  have hq : 0 < q := q_pos hh hh1 ht
  have := heatAmplitude_pos hC ha1 ht hr
  have := sub_pos.mpr $ outgoingTaper_lt_one d hinside
  have hs := le_of_lt $ half_pos $ pow_pos hr 2
  have hRp := lt_of_lt_of_le hr hrR
  have := heatAmplitude_pos hC ha1 ht hRp
  have hlow := le_trans' (terminalStress_ge_mass hC hh hh1 ht hr hrR (outgoingTaper_contDiff d y0) (outgoingTaper_deriv_nonneg d y0) (outgoingTaper_plateau d y0) hR) $ show r * b * Kr / (2 * q) * E ≤ _ by
    have := profile_pos ha1 (z := 2 * (1 - t) / (r ^ 2 / 2)) $ by positivity
    have : 0 < timeDenominator h t z := mul_pos hq $ L_pos hh hh1 ht
    gcongr ?_ / ?_ * _
    unfold Kr b heatAmplitude amplitudeExponent
    simp [radialProfile_source_formula]
    rw [mul_assoc r, mul_left_comm $ Λ ^ _, ← mul_assoc $ Λ ^ _]
    gcongr
    rw [← mul_rpow (by linarith) hs]
    exact rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) $ by linarith
    exact (strictAntiOn_of_deriv_neg (convex_Ici 0) (profile_contDiffOn ha1).continuousOn
      fun u hu ↦ by
        rw [← derivWithin_of_mem_nhds $ mem_interior_iff_mem_nhds.1 hu]
        exact profile_derivWithin_neg ha1 $ interior_subset hu).antitoneOn
      (mem_Ici.2 $ by positivity) (mem_Ici.2 $ by positivity)
      $ by gcongr
    gcongr
    exact mul_le_of_le_one_right hq.le $ by
      unfold CoordinateAlgebra.L
      nlinarith
  have hS := lt_of_lt_of_le (by positivity) hlow
  use hS
  refine le_trans ((div_le_iff₀ hS).mpr $ le_trans (axialBackwardStress_bound hC hh hh1 ht hr hrR (outgoingTaper_contDiff d y0) (outgoingTaper_bounds d y0) (outgoingTaper_deriv_nonneg d y0) (outgoingTaper_plateau d y0) hR).2 $ le_trans ?_ $
    le_of_eq_of_le (show (Λ - 1) * r / 2 * (2 / (q ^ CoordinateAlgebra.D h * (1 / 2))) * Kr ^ 2 * E = 4 * (Λ - 1) / b * (q ^ (1 - CoordinateAlgebra.D h) * Kr) * (r * b * Kr / (2 * q) * E) by
      unfold b
      rw [rpow_sub hq, rpow_one]
      field_simp
      ring) $ by gcongr) ?_
  gcongr ?_ * ?_ * _ * _
  rw [div_le_iff₀ $ by positivity]
  nlinarith
  rw [logScaleDerivative_eq hq, abs_div, abs_mul, abs_two, abs_of_pos $ mul_pos (rpow_pos_of_pos hq _) $ L_pos hh hh1 (p := p) ht]
  have := eta_sq_lt_one hh hh1 (p := p) ht
  gcongr
  nlinarith [(sq_lt_one_iff_abs_lt_one _).mp this]
  unfold SimilarityProfile.L CoordinateAlgebra.L
  nlinarith
  have := TailCone.finalAngular_suppressed d (switchStart d) (by
    unfold switchStart tailStart TailData.rampEnd
    linarith [decayHold_pos d])
  rw [finalAngular_tail d 0 $ by
    unfold switchStart
    linarith, tailShape_early d $ by
    unfold switchStart
    linarith] at this
  change outgoingAmplitude d * _ ≤ _ at this
  have hA := outgoingAmplitude_pos d
  trans 4 * (Λ - 1) / Λ⁻¹ * (4 * finalAngular d (d.releaseStart, 0) * d.h ^ 4)
  gcongr _ / ?_ * ?_
  rw [← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le hLam $ by
    unfold amplitudeExponent
    linarith
  exact le_trans (le_of_eq_of_le (by
    unfold Kr heatAmplitude releasedNormalization amplitudeExponent CoordinateAlgebra.D h radiusPoint
    simp [radialProfile_source_formula, mul_rpow hK.le hq.le, rpow_neg hs, -neg_add_rev]
    ring_nf) $ le_trans (mul_le_of_le_one_right (by positivity) $ profile_le_one ha1 (z := 2 * (1 - t) / (r ^ 2 / 2)) $ by positivity) $ mul_le_of_le_one_right hA.le $ mul_inv_le_one_of_le₀ (rpow_le_rpow (z := amplitudeExponent h) (by positivity) ((le_div_iff₀ hq).mp hX) $ by
    unfold amplitudeExponent
    linarith) $ by positivity) $ by nlinarith [d.rho_lt_half]
  grind
end TerminalPressure
-- === NavierStokes.HeatSwitchCone ===
open OutgoingProfile
namespace HeatSwitchCone
open CoordinateAlgebra HeatProfileExtension OutgoingCone OutgoingEntranceCone OutgoingHistories OutgoingDilation HeatedOutgoing TerminalCompensation ConeAlgebra
variable {anchor left C eta} (F : Profile)
local instance : Coe Profile Rfn := ⟨Profile.amp⟩
local instance : Coe Profile ℝ := ⟨Profile.h⟩
abbrev Coeff := TerminalCompensation.Coeff
abbrev Raw := (ℝ × Coeff) × Point
abbrev Control := (ℝ × Coeff) × (ℝ × Coeff)
def finitePrefixAt {P} a (f : P × Point → ℝ) (z : P × Point) :=
  ∫ t in a..z.2.1, f (z.1, (t, z.2.2))
section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
@[local fun_prop] theorem finitePrefixAt_contDiff [FiniteDimensional ℝ P]
    {a} {f : P × Point → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (finitePrefixAt a f) := by
  convert! contDiffOn_univ.1 (SmoothParameterIntegral.contDiffOn_intervalIntegral_of_smoothAt (F := fun (p : P × Point) t ↦ (p.2.1 - a) * f (p.1, (a + (p.2.1 - a) * t, p.2.2))) isOpen_univ zero_le_one fun _ _ _ _ ↦ by
    unfold SmAt
    fun_prop) using 1
  funext z
  simpa [finitePrefixAt] using (intervalIntegral.smul_integral_comp_add_mul (fun t ↦ f (z.1, (t, z.2.2))) (z.2.1 - a) a (a := 0) (b := 1)).symm
variable (z : Raw)
def freeE :=
  F.logE z.2 * (1 + OutgoingSchedule.sigma
    ((z.2.1 - switchStart F) / (3 / 10)) *
      (extension (1 + F)
        (2 * (1 - z.2.2 ^ 2) * z.1.1 * exp (-z.2.1)) - 1)) +
  shapedPatchAmplitude F z.2.2 * correction compensationPatch z.1.2
    (exp $ z.2.1 - patchClock F)
@[fun_prop] theorem freeE_contDiff : ContDiff ℝ ∞ $ freeE F := by
  have := extension_contDiff $ lt_add_of_pos_right 1 F.h_pos
  have := shapedPatchAmplitude_contDiff F
  unfold freeE correction
  fun_prop
@[simp] theorem freeE_zero p : freeE F (0, p) = F.logE p := by
  simp [freeE, extension_zero, F.h_pos, correction]
section
variable {P : Type*} (e : P × Point → ℝ) (p : P × Point)
def angularPatchHistory :=
  I F.reset p.2 + finitePrefixAt (patchClock F)
    (fun q ↦ exp (3 * q.2.1 / 2) * (e q - F.logE q.2)) p
def energyPatchHistory :=
  S F.reset F.amp p.2 - 1 / 2 * finitePrefixAt (patchClock F)
    (fun q ↦ exp q.2.1 * (e q ^ 2 - F.logE q.2 ^ 2)) p
def pressurePatchHistory :=
  Pi F.reset p.2 + 1 / 2 * finitePrefixAt (patchClock F)
    (fun q ↦ e q ^ 2 - F.logE q.2 ^ 2) p
end

def freeI := angularPatchHistory F (freeE F) z
def freeS := energyPatchHistory F (freeE F) z
def freePi := pressurePatchHistory F (freeE F) z
theorem freeI_contDiff : Sm $ freeI F := by
  have := I_smooth F.reset
  unfold Sm freeI angularPatchHistory
  fun_prop
theorem freeS_contDiff : Sm $ freeS F := by
  have := S_smooth F.reset F.amp_contDiff
  unfold Sm freeS energyPatchHistory
  fun_prop
theorem freePi_contDiff : Sm $ freePi F := by
  have := Pi_smooth F.reset
  unfold Sm freePi pressurePatchHistory
  fun_prop
variable (f : P × Point → ℝ) (z : (P × P) × Point)
def rawPoint := (z.1.1, z.2)
def value := f $ rawPoint z
def radialJet := rDeriv f (rawPoint z) (0, (1, 0))
def parameterJet := rDeriv f (rawPoint z) (z.1.2, (0, 1))
variable {f} {g : Point → ℝ} (hf : Sm f)
include hf
theorem value_contDiff : Sm $ value f := hf.comp $ contDiff_fst.fst.prodMk contDiff_snd
theorem radialJet_hasDerivAt v p :
    HasDerivAt (fun y ↦ value f (v, (y, p.2))) (radialJet f (v, p)) p.1 :=
  (hf.diff _).hasFDerivAt.comp_hasDerivAt _ $
    (hasDerivAt_const _ v.1).prodMk $ (hasDerivAt_id _).prodMk $ hasDerivAt_const _ p.2
theorem parameterJet_hasDerivWithinAt {g dg s}
    (hg : HasDerivWithinAt g dg s eta) y :
    HasDerivWithinAt (fun t ↦ f (g t, (y, t)))
      (parameterJet f ((g eta, dg), (y, eta))) s eta :=
  (hf.diff _).hasFDerivAt.comp_hasDerivWithinAt _ $
    hg.prodMk $ (hasDerivWithinAt_const _ _ _).prodMk $ hasDerivWithinAt_id _ _
variable (hg : Sm g)
include hg
theorem radialJet_zero
    (hzero : ∀ p, f (0, p) = g p) p : radialJet f (0, p) = dY g p :=
  (radialJet_hasDerivAt hf 0 p).unique $ by simpa [value, rawPoint, hzero] using dY_hasDerivAt hg p
theorem parameterJet_zero
    (hzero : ∀ eta, f (0, (p.1, eta)) = g (p.1, eta)) : parameterJet f (0, p) = dEta g p :=
  (funext hzero ▸ hasDerivWithinAt_univ.mp (parameterJet_hasDerivWithinAt hf
    (hasDerivWithinAt_const _ _ 0) p.1)).unique $ dEta_hasDerivAt hg p
end
open StressAlgebra
def angularPatchSource (p : Point) (I dI : ℝ) :=
  (1 - F.h) * I - axialExponent F.h * p.2 * dI -
    coordinateFactor p.2 * dEta (J F.reset F.amp) p +
    2 * (F.h - axialExponent F.h) * p.2 * J F.reset F.amp p

def axialPatchSource (p : Point) (S dS Pi dPi : ℝ) :=
  -W F.data F.amp p * F.logU p +
    axialExponent F.h * (M F.data F.amp p - p.2 * dEta (M F.data F.amp) p) / exp p.1 +
    (4 * F.h * p.2 * S - coordinateFactor p.2 * dS) / exp p.1 +
    4 * velocityExponent F.h * p.2 * Pi - coordinateFactor p.2 * dPi

variable (z : Control × Point)
def angularNumerator :=
  -W F.data F.amp z.2 * (exp (3 * z.2.1 / 2) * value (freeE F) z) +
    angularPatchSource F z.2 (value (freeI F) z) (parameterJet (freeI F) z)
def radialNumerator := value (freeE F) z - 2 * radialJet (freeE F) z
def familyQ := angularNumerator F z / (exp (3 * z.2.1 / 2) * value (freeE F) z)
def familyN :=
  axialPatchSource F z.2 (value (freeS F) z) (parameterJet (freeS F) z)
    (value (freePi F) z) (parameterJet (freePi F) z)
def familyA := radialNumerator F z / value (freeE F) z
theorem angularNumerator_continuous : Continuous $ angularNumerator F := by
  have := M_smooth F F.amp_contDiff
  have := freeI_contDiff F
  have := this.continuous_fderiv $ by simp
  have := J_smooth F.reset F.amp_contDiff
  unfold angularNumerator angularPatchSource W XW X coordinateFactor value parameterJet rawPoint
  fun_prop (disch := intro
                     positivity)
theorem radialNumerator_continuous : Continuous $ radialNumerator F := by
  unfold radialNumerator value radialJet rawPoint
  fun_prop
theorem familyN_continuous : Continuous $ familyN F := by
  have := M_smooth F F.amp_contDiff
  have := freeS_contDiff F
  have := this.continuous_fderiv $ by simp
  have := freePi_contDiff F
  have := this.continuous_fderiv $ by simp
  unfold familyN axialPatchSource W XW X coordinateFactor value parameterJet rawPoint
  fun_prop (disch := intro
                     positivity)
def realize (f : Raw → ℝ) delta (c : ℝ → Coeff) (p : Point) :=
  f ((delta, c p.2), p)
section
variable (XR : ℝ) (c : ℝ → Coeff) (p : Point)
def logE :=
  HeatedOutgoing.E F XR c (XR * exp p.1, p.2)
def logI := realize (freeI F) (1 / XR) c p
def logS := realize (freeS F) (1 / XR) c p
def logPi := realize (freePi F) (1 / XR) c p
variable (hXR : 0 < XR) (p : Point)
include hXR
variable {XR c}
theorem logE_eq_realize :
    logE F XR c p = realize (freeE F) (1 / XR) c p := by
  unfold logE realize HeatedOutgoing.E heatE multiplier ParametricHeatTail.diffusion freeE patchIncrement OutgoingDilation.E Profile.E switchRadius patchRadius radius switch scaledProfile
  simp [mul_div_cancel_left₀ _ hXR.ne', mul_div_mul_left _ _ hXR.ne', ← exp_sub, exp_neg, ← div_eq_mul_inv, div_div]
theorem freeE_at_radius y eta :
    freeE F ((1 / XR, c eta), (y, eta)) = logE F XR c (y, eta) :=
  (logE_eq_realize F hXR (y, eta)).symm

end
variable {XR} (w : CompensationWitness F XR C) {p : Point} (hp : p.2 ∈ parameterDomain)
def controls (eta : ℝ) : Control :=
  ((1 / XR, w.coefficients eta), (0, derivWithin w.coefficients enlargedBand eta))
theorem logE_before_patch (hXR : 0 < XR) c
    p (hp : p.1 ≤ patchClock F) : logE F XR c p = F.logE p := by
  rw [logE, E_before_patch F XR c p.2 (XR * exp p.1) hXR
    $ by positivity]
  unfold OutgoingDilation.E Profile.E
  simp [mul_div_cancel_left₀ _ hXR.ne']
  unfold patchRadius radius
  gcongr
section
variable (XR) (c : ℝ → Coeff) (p : Point)
def Qs :=
  -W F.data F.amp p +
    angularPatchSource F p (logI F XR c p)
      (derivWithin (fun eta ↦ logI F XR c (p.1, eta)) parameterDomain p.2) /
        (exp (3 * p.1 / 2) * logE F XR c p)
def Ns :=
  axialPatchSource F p
    (logS F XR c p) (derivWithin (fun eta ↦ logS F XR c (p.1, eta)) parameterDomain p.2)
    (logPi F XR c p) (derivWithin (fun eta ↦ logPi F XR c (p.1, eta)) parameterDomain p.2)
def radialA :=
  1 - 2 * deriv (fun y ↦ logE F XR c (y, p.2)) p.1 / logE F XR c p
def radialB :=
  2 * dY F.logU p / logE F XR c p
def ratio :=
  Ns F XR c p / (logE F XR c p * Qs F XR c p)
def sourceC :=
  1 - radialB F XR c p * ratio F XR c p / radialA F XR c p
def sourceJ :=
  ratio F XR c p + radialB F XR c p / radialA F XR c p
def normalV :=
  radialA F XR c p * (1 + (radialB F XR c p / radialA F XR c p) ^ 2)
def stressScale :=
  XR * exp p.1 * Qs F XR c p / L F p.2
def normalP :=
  stressScale F XR c p * sourceC F XR c p
def normalJ :=
  stressScale F XR c p * sourceJ F XR c p
def TrueAt (Z := 2 < normalV F XR c p) :=
  0 < Qs F XR c p ∧ 0 < radialA F XR c p ∧ Z ∧
  2 < normalP F XR c p ∧ normalV F XR c p < coneBound (normalP F XR c p) (normalJ F XR c p)
end
section
include hp
theorem realize_derivWithin (hf : Sm f) :
    derivWithin (fun eta ↦ realize f (1 / XR) w.coefficients (p.1, eta)) parameterDomain p.2 =
      parameterJet f (controls F w p.2, p) :=
  (parameterJet_hasDerivWithinAt hf ((hasDerivWithinAt_const _ _ _).prodMk
    $ (w.smooth.differentiableOn nofun p.2 $ band hp).hasDerivWithinAt.mono band) p.1).derivWithin
      $ uniqueDiffOn_Icc (by norm_num) p.2 hp
private theorem logE_pos : 0 < logE F XR w.coefficients p :=
  w.positive p.2 _ hp (mul_pos w.radius_pos $ exp_pos _)
theorem Qs_eq_family :
    Qs F XR w.coefficients p = familyQ F (controls F w p.2, p) := by
  have := logE_eq_realize F w.radius_pos p ▸ logE_pos F w hp
  unfold Qs logI
  rw [realize_derivWithin F w hp $ freeI_contDiff F, logE_eq_realize F w.radius_pos]
  unfold familyQ angularNumerator value rawPoint realize controls at *
  field_simp
theorem Ns_eq_family :
    Ns F XR w.coefficients p = familyN F (controls F w p.2, p) := by
  unfold Ns logS logPi
  rw [realize_derivWithin F w hp $ freeS_contDiff F,
    realize_derivWithin F w hp $ freePi_contDiff F]
  rfl
theorem radialA_eq_family :
    radialA F XR w.coefficients p = familyA F (controls F w p.2, p) := by
  have := logE_eq_realize F w.radius_pos p ▸ logE_pos F w hp
  rw [radialA, funext $ logE_eq_realize F w.radius_pos, familyA, radialNumerator, ← (radialJet_hasDerivAt (freeE_contDiff F) _ p).deriv]
  unfold value rawPoint controls realize at *
  field_simp
open intervalIntegral in
variable (p) in
theorem logPi_eq_canonical :
    logPi F XR w.coefficients p =
      HeatedOutgoing.Pi F XR w.coefficients (XR * exp p.1, p.2) := by
  rcases p with ⟨y, η⟩
  have hXR := w.radius_pos
  have := w.axisDatum_eq η hp
  simp only [logPi, realize, freePi, pressurePatchHistory, finitePrefixAt,
    freeE_at_radius F hXR (c := w.coefficients)]
  unfold HeatedOutgoing.Pi axisDatum Profile.axisDatum Profile.pressureWeight at *
  set k := canonicalKernel F XR w.coefficients η
  have hg x : exp x * (XR * k (XR * exp x)) = logE F XR w.coefficients (x, η) ^ 2 := by
    simp [k, HeatedOutgoing.canonicalKernel, logE]
    field_simp
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn _).1 $ image_univ ▸ range_exp ▸ ((integrableOn_Ioi_comp_mul_left_iff k 0 hXR).2 $ by simpa using w.canonicalKernel_integrable η hp).const_mul XR
  let g X := XR * k (XR * X)
  have := (exp_subst_Ioi (g := g) fun _ ↦ rfl).1
  have := integral_comp_exp_Ioi g y
  simp_all [g, MeasureTheory.integral_const_mul, integral_comp_mul_left_Ioi _ _ hXR, mul_inv_cancel_left₀ hXR.ne']
  have hfi := FuturePressureBounds.corrected_square_integrable F.reset η
  have := Pi_eq_future_integral F.reset y η
  have := setIntegral_congr_fun (μ := volume) measurableSet_Iic fun t ht ↦ congrArg (· ^ 2) $ logE_before_patch F hXR w.coefficients (t, η) ht
  have := integral_Iic_add_Ioi (b := patchClock F) hi.integrableOn hi.integrableOn
  have := integral_Iic_add_Ioi (b := patchClock F) hfi.integrableOn hfi.integrableOn
  unfold Profile.logE OutgoingHistories.E at *
  rw [integral_sub hi.intervalIntegrable hfi.intervalIntegrable, ← integral_Ioi_sub_Ioi' hi.integrableOn hi.integrableOn, ← integral_Ioi_sub_Ioi' hfi.integrableOn hfi.integrableOn]
  linarith
end
theorem preserves_true_cone (h : CleanOutgoingCone F.reset anchor left) (ha : 0 < anchor) C :
    ∃ XR0, ∀ XR, XR0 ≤ XR →
      ∀ w : CompensationWitness F XR C, ∀ p ∈ trueWindow F, TrueAt F XR w.coefficients p := by
  let O := fun z ↦
    let e := value (freeE F) z
    let a := familyA F z
    let b := 2 * dY F.logU z.2 / e
    let r := familyN F z / (e * familyQ F z)
    let c := 1 - b * r / a
    let v := a * (1 + (b / a) ^ 2)
    ![familyQ F z, a, c, v, 2 * c ^ 2 - (v - 2) * (r + b / a) ^ 2]
  have hE p : F.logE p ≠ 0 := ne_of_gt $ E_pos _ p
  have h0 p : O (0, p) = ![OutgoingHistories.Qs F.reset F p, coneA F.reset p,
      OutgoingCone.sourceC F.reset F p, OutgoingCone.normalV F.reset F p,
      leadingGap F.reset F p] := by
    dsimp [O, value, rawPoint]
    rw [freeE_zero, show familyQ F (0, p) = OutgoingHistories.Qs F.reset F p by
        rw [Qs_integrated]
        simp [familyQ, angularNumerator, angularPatchSource, value, rawPoint, freeI, angularPatchHistory, finitePrefixAt,
          parameterJet_zero (freeI_contDiff F) $ I_smooth F.reset]
        rw [← angularWeight, angularWeight_eq, OutgoingHistories.E]
        unfold Profile.logE at *
        field_simp [hE p], show familyN F (0, p) = OutgoingHistories.Ns F.reset F p by
        rw [Ns_integrated]
        simp [familyN, axialPatchSource, value, rawPoint, freeS, energyPatchHistory, freePi, pressurePatchHistory, finitePrefixAt,
          parameterJet_zero (freeS_contDiff F) $ S_smooth F.reset F.amp_contDiff,
          parameterJet_zero (freePi_contDiff F) $ Pi_smooth F.reset]
        rfl, show familyA F (0, p) = coneA F.reset p by
        rw [coneA_eq_E_derivative]
        unfold familyA radialNumerator value rawPoint
        simp [
          radialJet_zero (freeE_contDiff F) F.logE_contDiff, sub_div, hE]
        rfl]
    rfl
  let s := fun z ↦ z.1.1.1 * L F z.2.2 / (exp z.2.1 * O z 0)
  let Pf := fun z ↦ O z 0 ⊓ (O z 1 ⊓ ((O z 3 - 2) ⊓ ((O z 2 - s z * O z 3) ⊓ (O z 4 - s z * (4 * O z 2 * O z 3)))))
  choose ε h1 hU using Metric.nhds_basis_closedBall.eventually_iff.1 $ (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually (P := fun c p ↦ 0 < Pf (c, p)) fun p hp ↦ by
    choose hR hv using h.2 p hp
    choose hQ hA hP hr using hR
    have hc := (true_cone_iff hv).1 ⟨hP, hr⟩
    have hs : 0 < p1 anchor _ _ p := div_pos (mul_pos (mul_pos ha $ exp_pos _) hQ) $ L_pos F.h_nonneg F.h_lt_half $ parameter_square_le_one $ abs_le.mpr hp.2
    unfold OutgoingCone.normalP OutgoingCone.normalJ at hc
    have := (value_contDiff $ freeE_contDiff F).continuous
    have := angularNumerator_continuous F
    have := familyN_continuous F
    have := radialNumerator_continuous F
    have := (dY_smooth F.logU_contDiff).continuous
    have := continuousAt_pi.1 (show ContinuousAt O (0, p) by
      dsimp [O, familyQ, familyA]
      fun_prop (disch := simp [value, rawPoint, hE, show angularNumerator F (0, p) ≠ 0 from fun hn ↦ hQ.ne $ by simpa [O, Profile.amp, familyQ, hn] using congrFun (h0 p) 0, show radialNumerator F (0, p) ≠ 0 from fun hn ↦ hA.ne $ by simpa [O, familyA, hn] using congrFun (h0 p) 1]))
    apply (show ContinuousAt Pf (0, p) by
      unfold Pf s L
      fun_prop (disch := simp [h0, Profile.amp, ne_of_gt hQ])).tendsto.eventually_const_lt
    unfold Pf s
    simp [h0, Profile.amp, hQ, hA, hv, leadingGap]
    use pos_of_mul_pos_right (by linarith) hs.le, (mul_lt_mul_iff_right₀ $ sq_pos_of_pos hs).1 $ by nlinarith
  apply eventually_atTop.1
  filter_upwards [tendsto_inv_atTop_zero.eventually $ ge_mem_nhds h1, ((tendsto_id.atTop_mul_const $ exp_pos $ switchStart F).const_div_atTop C).eventually $ ge_mem_nhds h1] with XR hx hle w p hp
  have hW0 := w.radius_pos
  have q2 := hp.2
  have hd := hU (x := controls F w p.2) (by simp [controls, abs_of_nonneg hW0.le, hx, le_trans (w.coefficient_bound p.2 $ band q2) hle, le_trans (w.derivative_bound p.2 $ band q2) hle]) p hp
  let S := stressScale F XR w.coefficients p
  simp only [Pf, O, ← Qs_eq_family F w q2, ← Ns_eq_family F w q2, ← radialA_eq_family F w q2, show value (freeE F) (controls F w p.2, p) = logE F XR w.coefficients p from (logE_eq_realize F hW0 p).symm, lt_inf_iff, sub_pos] at hd
  choose hq ha hv hcv hg using hd
  have hSpos : 0 < S := div_pos (by positivity) $ L_pos F.h_nonneg F.h_lt_half $ parameter_square_le_one $ abs_le.mpr q2
  rw [show s (controls F w p.2, p) = S⁻¹ by
    unfold s O
    simp [← Qs_eq_family F w q2]
    unfold controls S stressScale
    field_simp, inv_mul_lt_iff₀ hSpos] at *
  use hq, ha, hv, lt_trans hv hcv, finite_amplitude_cone hSpos (lt_trans hv hcv) hcv hg
theorem logE_continuous_radial (hXR : 0 < XR) c :
    Continuous fun y ↦ logE F XR c (y, eta) := by
  simp [logE_eq_realize F hXR, realize]
  fun_prop
end HeatSwitchCone
end NavierStokes
end
