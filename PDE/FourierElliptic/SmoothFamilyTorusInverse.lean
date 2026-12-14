import PDE.JetAlgebra.EdgeWeights
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Torus inverses for smooth families

Parameter smoothness of torus averages, torus-mean linearity, and the torus inverse for smooth
families of data with smoothness, solution and jet-bound properties.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
open scoped ContDiff Topology ComplexConjugate
namespace NavierStokes
open RadialAlias
noncomputable section
open Filter Function MeasureTheory Set WeightedClasses RadialPullback SmoothFourierData

-- === NavierStokes.ParametricTorusInverse ===
namespace ParametricTorusInverse
open TorusInverse
universe u
open TorusAverages
section
variable {D P F : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

open SmoothParameterIntegral ContinuousLinearMap
abbrev μ := (volume : Measure Plane).restrict fundamentalSquare
variable (L : LinR P D) (T : LinR Plane D) {g : D → F} (hg : Sm g)
include hg
theorem squareAverage_taylor :
    HasFTaylorSeriesUpTo ∞ (fun p ↦ squareAverage (fun Y ↦ g (L p + T Y)))
      (fun p j ↦ ∫ Y, jet (fun x y ↦ g (L x + T y)) j p Y ∂μ) :=
  hasFTaylorSeriesUpToOn_univ_iff.mp $
    hasFTaylorSeriesUpToOn_setIntegral isOpen_univ (isCompact_Icc.prod isCompact_Icc)
      (measurableSet_Ico.prod measurableSet_Ico) (prod_mono Ico_subset_Icc_self Ico_subset_Icc_self)
      fun _ _ _ _ ↦ by
        unfold SmAt
        fun_prop

theorem squareAverage_fderiv p v :
    fderiv ℝ (fun q ↦ squareAverage (fun Y ↦ g (L q + T Y))) p v =
      squareAverage (fun Y ↦ fderiv ℝ g (L p + T Y) (L v)) := by
  rcases nat_le_infty 1 with h1
  let J := jet (fun x y ↦ g $ L x + T y) 1 p
  have ht Y : J Y =
      (jDeriv 1 g $ L p + T Y).compContinuousLinearMap fun _ ↦ L := by
    simpa [J, jet, comp_def, iteratedFDeriv_comp_add_right] using
      L.iteratedFDeriv_comp_right (hg.comp $ contDiff_id.add contDiff_const) p h1
  rw [((squareAverage_taylor L T hg).hasFDerivAt (by simp) p).fderiv, continuousMultilinearCurryFin1_apply,
    ContinuousMultilinearMap.integral_apply (squareIntegrable $ funext ht ▸ by fun_prop : Integrable J μ)]
  simp [ht, squareAverage]

end

theorem directionalInverse_average d {a} (ha : Rapid a) :
    squareAverage (directionalInverse d a) = 0 := by
  simpa [directionalInverse, inverseCoeff, multiplier] using squareAverage_series (ha.inverseCoeff d)

end ParametricTorusInverse

-- === NavierStokes.FourierAlias ===
section
open scoped Interval
namespace FourierAlias
open TorusAverages
section
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
abbrev torusMean (f : Plane → F) : F := squareAverage f
theorem torusMean_smul (c : ℝ) (f : Plane → F) :
    torusMean (c • f ·) = c • torusMean f :=
  integral_smul c f
section
variable {f g : Plane → F} (hf : Continuous f) (hg : Continuous g)
include hf hg
theorem torusMean_add :
    torusMean (fun Y ↦ f Y + g Y) = torusMean f + torusMean g :=
  integral_add (squareIntegrable hf) (squareIntegrable hg)
theorem torusMean_sub :
    torusMean (fun Y ↦ f Y - g Y) = torusMean f - torusMean g :=
  integral_sub (squareIntegrable hf) (squareIntegrable hg)
end
end
end FourierAlias
end

namespace PressureStream
/-- Read the first two levels of a chart with the slow triple as its first factor. -/
abbrev _root_.Prod.radialCoord {S T} (x : (ℝ × S) × T) := x.1.1
abbrev _root_.Prod.slowPair {S T} (x : (ℝ × S) × T) := x.1.2
abbrev _root_.Prod.parameter {S T} (x : (ℝ × S) × T) := x.1
abbrev _root_.Prod.torusCoord {S T} (x : (ℝ × S) × T) := x.2
abbrev Lift (S : Type) := (ℝ × S) × Plane

abbrev torusPoint {S : Type} (p : ℝ × S) (Y : Plane) : Lift S := (p, Y)

theorem continuous_torusPoint {S} [TopologicalSpace S] (p : ℝ × S) :
    Continuous (torusPoint p) := continuous_const.prodMk continuous_id

variable {S : Type}
section
variable (x : Lift S) (Y : Plane)
abbrev torusFiber : Lift S := (x.1, Y)
abbrev waveFiber (θ : ℝ) : Lift S × ℝ :=
  (torusFiber x Y, θ)
end

theorem torusFiber_eq {S} {p q : Lift S} (h : q.parameter = p.parameter) :
    torusFiber p q.torusCoord = q := by grind

section
open ContinuousLinearMap
variable [NormedAddCommGroup S] [NormedSpace ℝ S]
abbrev parameterProjection : LinR (Lift S) (ℝ × S) := fst ℝ _ _
abbrev torusProjection : LinR (Lift S) Plane := snd ℝ _ _
abbrev parameterInclusion : LinR (ℝ × S) (Lift S) := inl ℝ _ _
abbrev torusInclusion : LinR Plane (Lift S) := inr ℝ _ _
theorem torusPoint_add (p : ℝ × S) Y W :
    torusPoint p (Y + W) = torusPoint p Y + torusInclusion W := by simp
end

end PressureStream

-- === NavierStokes.SmoothFamilyTorusInverse ===
namespace SmoothFamilyTorusInverse
open TorusInverse ContinuousLinearMap Metric ParametricTorusInverse PressureStream
abbrev Source P := Lift P → ℂ

variable {P} [NormedAddCommGroup P] [NormedSpace ℝ P] (f : Source P)
section
variable (p : ℝ × P)
def slice := fun Y ↦ f (torusPoint p Y)
def Periodic : Prop :=
  ∀ p, UnitPeriodic $ slice f p
def coefficient (k : Frequency) : ℂ :=
  SmoothFourierData.coefficient (slice f p) k
abbrev ZeroMean : Prop := ∀ p, TorusAverages.squareAverage (slice f p) = 0
end
def inverse (d : Direction) (f : Source P) (z : Lift P) : ℂ :=
  directionalInverse d (coefficient f (parameterProjection z)) z.2
def fixedPartial v (f : Source P) z :=
  rDeriv f z v
def parameterPartial (v : ℝ × P) (f : Source P) : Source P :=
  fixedPartial (torusPoint v 0) f
section
variable {f}
section
variable (hf : Sm f)
include hf
theorem slice_smooth p :
    Sm $ slice f p :=
  hf.comp $ contDiff_const.prodMk contDiff_id
theorem fixedPartial_smooth {v} :
    Sm $ fixedPartial v f :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const
theorem slice_hasFDerivAt p Y :
    HasFDerivAt (slice f p)
      ((rDeriv f (torusPoint p Y)).comp torusInclusion) Y :=
  (hf.diff _).hasFDerivAt.comp Y $ hasFDerivAt_prodMk_right p Y
theorem coefficient_smooth k : Sm (coefficient f · k) := by
  unfold coefficient SmoothFourierData.coefficient slice
  simpa [TorusAverages.squareAverage] using (squareAverage_taylor parameterInclusion torusInclusion $ (kernel_smooth k).snd'.mul hf).contDiff

theorem coefficient_fderiv_apply k p v :
    rDeriv (coefficient f · k) p v = coefficient (parameterPartial v f) p k := by
  simpa [↓(((kernel_smooth k).diff _).hasFDerivAt.comp _ hasFDerivAt_snd).fun_mul (hf.diff _).hasFDerivAt |>.fderiv] using! squareAverage_fderiv parameterInclusion torusInclusion (((kernel_smooth k).comp contDiff_snd).mul hf) p v
end
variable (hp : Periodic f)
include hp
theorem fixedPartial_periodic v :
    Periodic $ fixedPartial v f := by
  intro p Y k
  unfold slice fixedPartial
  simp only [torusPoint_add, ← fderiv_comp_add_right]
  congr 2 with x
  simpa [slice, torusPoint_add] using hp x.1 x.2 k
end

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem norm_jet_partial {f : E → F} (hf : Sm f) {v n z} :
    ‖jDeriv n (rDeriv f · v) z‖ ≤
      ‖v‖ * ‖jDeriv (n + 1) f z‖ := by
  simpa [norm_iteratedFDeriv_fderiv] using
    norm_iteratedFDeriv_clm_apply_const
      (hf.fderiv_right le_rfl).contDiffAt $ nat_le_infty n
     

abbrev multiplierTerm (d : Direction) f k
    (z : Lift P) := multiplier d k * coefficient f (parameterProjection z) k * mode k z.torusCoord

section
variable (d : Direction)
section
variable {f} (hf : Sm f)
include hf
theorem multiplierTerm_smooth k :
    Sm (multiplierTerm d f k) :=
  (contDiff_const.mul $ (coefficient_smooth hf k).comp parameterProjection.contDiff).mul $
    (mode_smooth k).comp torusProjection.contDiff

open Fin JetBounds FourierAlias in
/-- Differentiation of a Fourier term acts on its source. The same summable
majorant therefore controls every jet, at a cost of finitely many source jets. -/
theorem multiplierTerm_jet (hp : Periodic f)
    j p Y {C} (hC : 0 ≤ C)
    (h : ∀ i ≤ j + 5, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ‖jDeriv i f (torusPoint p (x, y))‖ ≤ C) k :
    ‖jDeriv j (multiplierTerm d f k) (torusPoint p Y)‖ ≤ 6 * ‖omega⁻¹‖ * (3 ^ 5 * C) * (weight k ^ 4)⁻¹ := by
  apply ContinuousMultilinearMap.opNorm_le_bound
  positivity
  intro v
  induction j generalizing f C
  simp [norm_mode]
  grw [norm_multiplier_le, norm_inv, ← coefficient_polynomial_bound (slice_smooth hf p) (hp p) 5 _ k]
  field_simp
  rfl
  intro z hz
  have hx := Ico_subset_Icc_self hz.1
  have hy := Ico_subset_Icc_self hz.2
  unfold slice
  constructor
  simpa using h 0 bot_le z.1 hx z.2 hy
  apply (h _ le_rfl z.1 hx z.2 hy).trans'
  simpa using affine_contraction_at torusInclusion (torusPoint p 0) (norm_inr_le_one ..) hf.contDiffAt
  rename_i ih
  have hpartial v :
      (fderiv ℝ (multiplierTerm d f k) · v) = multiplierTerm d (fixedPartial v f) k := by
    funext ⟨q, W⟩
    erw [(((((coefficient_smooth hf k).diff _).hasFDerivAt.comp _
        hasFDerivAt_fst).const_mul _).mul ((mode_hasFDerivAt k _).comp _ hasFDerivAt_snd)).fderiv, multiplierTerm]
    simp [coefficient_fderiv_apply hf, show coefficient (fixedPartial v f) q k = coefficient (parameterPartial v.1 f) q k + phase k v.2 * coefficient f q k from
      (congrArg torusMean $ funext fun Y ↦ by simp [slice, fixedPartial, (slice_hasFDerivAt hf _ Y).fderiv, ← mul_add, ← map_add]).trans $
      (torusMean_add ((kernel_smooth k).continuous.mul (slice_smooth (fixedPartial_smooth hf) _).continuous) $
        (kernel_smooth k).continuous.mul $ ((slice_smooth hf _).continuous_fderiv nofun).clm_apply continuous_const).trans $
      congrArg _ $ coefficient_directional (slice_smooth hf _) (hp _) _ _]
    ring
  rw [iteratedFDeriv_succ_apply_right, ← iteratedFDeriv_clm_apply_const_apply
    ((multiplierTerm_smooth d hf k).fderiv_right le_rfl)
    $ nat_le_infty _, hpartial]
  apply (ih (fixedPartial_smooth hf) (fixedPartial_periodic hp _)
    _ (fun i hi x hx y hy ↦
      le_trans (norm_jet_partial hf) $ mul_le_mul_of_nonneg_left
        (h _ (by omega) x hx y hy) $ norm_nonneg _) $ init v).trans_eq
  simp [prod_univ_castSucc, init]
  ring
  positivity
end

variable [FiniteDimensional ℝ P] {f} (hf : Sm f) (hp : Periodic f)
include hf hp

theorem multiplierSeries_taylor :
    HasFTaylorSeriesUpTo ∞ (fun z ↦ ∑' k, multiplierTerm d f k z)
      (fun z n ↦ ∑' k, jDeriv n (multiplierTerm d f k) z) := by
  refine (hasFTaylorSeriesUpTo_top_iff' le_rfl).2 ⟨fun z ↦ (continuousMultilinearCurryFin0 ..).toContinuousLinearEquiv.map_tsum, fun n z ↦ ?_⟩
  obtain ⟨C, hC, hjet⟩ := PhaseJetBounds.compact_jet_bound isOpen_univ hf.contDiffOn
    ((isCompact_closedBall z.1 1).prod $ isCompact_Icc.prod isCompact_Icc) (subset_univ _) $ n + 6
  have hbound {w i} (hw : dist w z < 1) (hi : i ≤ n + 1) := multiplierTerm_jet d hf hp i _ w.2 (by linarith)
      fun j hj x hx y hy ↦ hjet _ (by exact ⟨le_of_lt (max_lt_iff.1 hw).1, hx, hy⟩) j $ by omega
  refine (hasFDerivAt_tsum_of_isPreconnected (summable_weight_inv_four.mul_left _) isOpen_ball (convex_ball z 1).isPreconnected
    (fun k w _ ↦ ((multiplierTerm_smooth d hf k).differentiable_iteratedFDeriv (by
      norm_cast
      simp) w).hasFDerivAt)
    (fun k w hw ↦ le_of_eq_of_le norm_fderiv_iteratedFDeriv $ hbound hw le_rfl k)
    (mem_ball_self zero_lt_one) ((summable_weight_inv_four.mul_left _).of_norm_bounded $ hbound (mem_ball_self zero_lt_one) n.le_succ) $ mem_ball_self zero_lt_one).congr_fderiv ?_
  simp_rw [fderiv_iteratedFDeriv]
  exact (continuousMultilinearCurryLeftEquiv ..).toContinuousLinearEquiv.map_tsum.symm

end

variable [FiniteDimensional ℝ P] {f} in
theorem inverse_smooth d (hf : Sm f) (hp : Periodic f) : Sm $ inverse d f :=
  (multiplierSeries_taylor d hf hp).contDiff
variable [FiniteDimensional ℝ P] (d : Direction) in
theorem inverse_solves {f : Source P} (hf : Sm f)
    (hp : Periodic f) (hm : ZeroMean f) :
    directionalDeriv ((0 : P), vector d) (inverse d f) = f := by
  ext
  exact (DFunLike.congr_fun (slice_hasFDerivAt (inverse_smooth d hf hp) _ _).fderiv _).symm.trans $ inverse_solves_smooth_periodic d
    (slice_smooth hf _) (hp _) (hm _) _
variable [FiniteDimensional ℝ P]
open JetBounds in
theorem inverse_finiteJets d n :
    ∃ K, 0 ≤ K ∧ ∀ (f : Source P) (S : Set (ℝ × P)) (C : ℝ), Sm f → Periodic f → 0 ≤ C →
      FiniteJetBound (n + 5) f (parameterProjection ⁻¹' S) C →
      FiniteJetBound n (inverse d f) (parameterProjection ⁻¹' S) (K * C) := by
  constructor
  constructor
  swap
  intro f S C hf hp hC h z hz j hj
  dsimp
  erw [jDeriv, ← (multiplierSeries_taylor d hf hp).eq_iteratedFDeriv (nat_le_infty j) z]
  exact (tsum_of_norm_bounded (summable_weight_inv_four.hasSum.mul_left _) $ multiplierTerm_jet d hf hp j _ _ hC
    fun i hi _ _ _ _ ↦ h _ ‹_› i $ by omega).trans_eq $ by rw [mul_right_comm, ← mul_assoc]
  positivity
end SmoothFamilyTorusInverse
