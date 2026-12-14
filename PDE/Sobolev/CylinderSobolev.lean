import PDE.Sobolev.CylinderL2
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Derivative-word Sobolev norms on ℝ³ × 𝕋

Cylinder coordinates, Sobolev norms defined by derivative words on `ℝ³ × 𝕋` and on compact
localizations, Sobolev embedding for general smooth fields on `ℝ³`, mollifiers and their uniform
bounds, graph traces and Lagrangian graph pullbacks.
-/

open Asymptotics Filter FourierTransform Function LineDeriv MeasureTheory Metric SchwartzMap Topology
open scoped ContDiff NNReal RealInnerProductSpace

variable {E F V α : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [MeasurableSpace α]
noncomputable section
section
open EulerLiftedGradientSpace EulerMetricTransport EulerSobolev EulerTransportDerivatives EulerSobolevDerivativeNorm Real Fin ENNReal EulerGevrey EuclideanSpace EulerSmoothLimit InnerProductSpace EulerSmoothSobolev ContinuousMultilinearMap AddCircle Finset

namespace EulerCylinderCoordinates

open Measure PiLp Set WithLp

/-- Euclidean coordinate zero is the angle; coordinates one through three are spatial. -/
def coordinateLinearEquiv : Domain 4 ≃ₗ[ℝ] LiftTangent where
  toFun z := (toLp 2 (z ·.succ), z 0)
  invFun p := toLp 2 $ cons p.2 (p.1 ·)
  left_inv _ := congrArg _ $ cons_self_tail _
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate isomorphism, continuous in both directions. -/
def coordinateEquiv  :=
  coordinateLinearEquiv.toContinuousLinearEquiv

@[simp] theorem coordinateEquiv_apply  z :
    coordinateEquiv z = (toLp 2 (z ·.succ), z 0) := rfl

/-- Euclidean coordinates for the actual quotient covering map. -/
def euclideanCover :=
  coveringMap ∘ coordinateEquiv

variable (a)

/-- Euclidean measure restricted to one fundamental angular strip. -/
def stripMeasure := volume.restrict {z : Domain 4 | z 0 ∈ Ioc a (a + period)}

theorem euclideanCover_fundamental_measurePreserving :
    MeasurePreserving euclideanCover (stripMeasure a) liftMeasure := by
  rcases ((volume_preserving_piFinSuccAbove _ 0).comp $ volume_preserving_ofLp $ Fin 4).restrict_preimage
    $ measurableSet_Ioc.prod .univ with h
  rw [volume_eq_prod, ← restrict_prod_eq_prod_univ, prod_univ] at h
  exact (measurePreserving_swap.comp $ (AddCircle.measurePreserving_mk period a).prod $ volume_preserving_toLp _).comp h

theorem chartSupport_measure_le :
    volume.restrict (closedBall 0 $ 2 * period) ≤ sum fun i : Fin 6 ↦ stripMeasure $ (i - 3) * period := by
  apply le_trans (restrict_mono_set volume _) restrict_iUnion_le
  simp [Set.subset_def, exists_fin_succ]
  grind [norm_apply_le, norm_eq_abs, period_pos.out]

end EulerCylinderCoordinates
open EulerCylinderCoordinates

/-! Actual derivative-word Sobolev norms on R³ × T and compact localizations. -/

namespace EulerCylinderSobolev

/-- The four coordinate directions, with angle first and the spatial coordinates following. -/
def standardDirection i :=
  coordinateEquiv $ single i 1

@[simp] theorem standardDirection_zero : standardDirection 0 = (0,1) := by
  rfl

@[simp] theorem standardDirection_succ  i :
    standardDirection i.succ = (single i 1, 0) := by
  ext
  all_goals simp [standardDirection]

section

variable [NormedSpace ℝ V] (f : _ → F)

/-- Ordered actual derivatives on the cylinder; the head is differentiated last. -/
def iteratedFieldDerivative : {n : ℕ} → (Fin n → Fin 4) →
    (LiftDomain → F) → LiftDomain → F
  | 0, _, f => f
  | _n+1, w, f => fieldDerivative (standardDirection $ w 0)
      $ iteratedFieldDerivative (tail w) f

/-- The actual field lifted to Euclidean coordinates centered at a cylinder point. -/
def euclideanLift x :=
  localFieldLift f x ∘ coordinateEquiv

variable {n} (L : CLM F V) (w : Fin n → Fin 4) (f : _ → F) (hf : LiftSmooth f) (x z)

@[simp] theorem iteratedFieldDerivative_zero (w : Fin 0 → _) :
    iteratedFieldDerivative w f = f := rfl

@[simp] theorem iteratedFieldDerivative_succ (w : Fin (n+1) → _)
    (f : _ → F) :
    iteratedFieldDerivative w f = fieldDerivative (standardDirection $ w 0)
      (iteratedFieldDerivative (tail w) f) := rfl
/-- A concrete norm: the sum of L² norms of all ordered coordinate derivatives up to order `s`. -/
def liftSobolevNorm s (f : LiftDomain → F)
  :=
  ∑ n ∈ range (s+1), ∑ w : Fin n → Fin 4,
    (eLpNorm (iteratedFieldDerivative w f) 2 liftMeasure).toReal

include hf

theorem euclideanLift_smooth :
    ContDiff ℝ ∞ $ euclideanLift f x := (hf x).comp coordinateEquiv.contDiff

theorem _root_.EulerVectorCylinder.postcomp_smooth :
    ContDiff ℝ ∞ $ localFieldLift (L ∘ f) x := L.contDiff.comp $ hf x

theorem iteratedFieldDerivative_smooth :
    ContDiff ℝ ∞ $ localFieldLift (iteratedFieldDerivative w f) x := by
  induction n generalizing x
  all_goals simp [*, fieldDerivative_smooth]

/-- The word derivative is exactly the corresponding coordinate entry of the Fréchet tensor. -/
theorem euclideanLift_iteratedFieldDerivative :
    euclideanLift (iteratedFieldDerivative w f) x z =
      iteratedFDeriv ℝ n (euclideanLift f x) z
        fun j ↦ single (w j) 1 := by
  induction n generalizing z
  simp
  rename_i ih
  erw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply, ← funext $ ih _]
  unfold euclideanLift
  erw [localFieldLift_fieldDerivative, coordinateEquiv.comp_right_fderiv]
  rfl
  apply (euclideanLift_smooth f hf x).differentiable_iteratedFDeriv
  norm_cast
  simp

theorem _root_.EulerRealCylinder.iteratedFieldDerivative_postcomp :
    iteratedFieldDerivative w (L ∘ f) = L ∘ iteratedFieldDerivative w f := by
  induction n
  rfl
  simp [*]
  exact funext $ EulerLiftedCurl.fieldDerivative_linear L _ (iteratedFieldDerivative_smooth _ f hf) _

variable (n)

/-- Tensor operator norms are controlled by the actual coordinate-word derivatives. -/
theorem euclideanLift_tensor_norm_le :
    ‖iteratedFDeriv ℝ n (euclideanLift f x) z‖ ≤
      ∑ w : Fin n → _, ‖euclideanLift (iteratedFieldDerivative w f) x z‖ :=
  by
  grw [multilinear_norm_le_coordinate_sum]
  simp [euclideanLift_iteratedFieldDerivative _ f hf]

/-- The same convolution defined directly on the cylinder, with the usual negative translation. -/
def cylinderConvolution (φ : ContDiffBump (0 : Domain 4))
    (f : LiftDomain → F) x :=
  ∫ y, φ.normed volume y • f (x - euclideanCover y)

end

/-- A fixed compact smooth localizer, supported in the chart neighborhood and equal to one at zero. -/
def localBump : ContDiffBump (0 : Domain 4) :=
  ⟨period, 2 * period, Fact.out, lt_two_mul_self Fact.out⟩

variable {d} (b : ContDiffBump (0 : Domain d))

/-- A finite bound for each derivative of a bump. -/
def bumpBound (j : ℕ) : NNReal :=
  ⟨SchwartzMap.seminorm ℝ 0 j $ b.hasCompactSupport.toSchwartzMap b.contDiff, apply_nonneg _ _⟩

/-- Finite Leibniz coefficient of a bump at derivative order `n`. -/
def bumpCoeff n :=
  ∑ j ∈ range (n+1), n.choose j * bumpBound b j

/-- Finite Leibniz coefficient controlling localization at derivative order `n`. -/
def bumpCoefficient := bumpCoeff localBump

/-- A concrete finite embedding constant depending only on the circle period. -/
def cylinderEmbeddingConstant  :=
  embeddingConstant 4 3 * 25 * 6 ^ (1/2 : ℝ) *
    (bumpCoefficient 0 + (2 * π) ^ (-3 : ℤ) * 4 * bumpCoefficient 3)

theorem cylinderEmbeddingConstant_nonneg : 0 ≤ cylinderEmbeddingConstant := by
  unfold cylinderEmbeddingConstant embeddingConstant
  positivity

variable {s m n} (h : m+n ≤ s) (v : Fin n → Fin 4)
  (w : Fin m → Fin 4) (f : _ → F)

variable (s) in
theorem liftSobolevNorm_nonneg : 0 ≤ liftSobolevNorm s f := by
  unfold liftSobolevNorm
  positivity

/-- Composing two actual derivative words gives a word of the combined length. -/
theorem iteratedFieldDerivative_comp_exists :
    ∃ u : Fin (m+n) → _, iteratedFieldDerivative v
      (iteratedFieldDerivative w f) = iteratedFieldDerivative u f := by
  induction n
  bound
  rename_i ih
  rcases ih $ tail v with ⟨u, hu⟩
  use cons (v 0) u
  simp_all

theorem word_L2_le_liftSobolevNorm {s n} (hn : n ≤ s) (w : Fin n → _)
    (f : _ → F) :
    (eLpNorm (iteratedFieldDerivative w f) 2 liftMeasure).toReal ≤
      liftSobolevNorm s f :=
  (single_le_sum (by
    intros
    positivity) $ by grind).trans'
    $ single_le_sum (fun v _ ↦ @toReal_nonneg $ eLpNorm (iteratedFieldDerivative v f) _ _) $ mem_univ w

theorem word_H3_le (h : m + 3 ≤ s) :
    liftSobolevNorm 3 (iteratedFieldDerivative w f) ≤ 85 * liftSobolevNorm s f :=
  le_of_le_of_eq (sum_le_sum fun n hn ↦ sum_le_sum fun v _ ↦
    (iteratedFieldDerivative_comp_exists v w f).choose_spec ▸ word_L2_le_liftSobolevNorm (s := s) (by grind) _ f) $ by
      simp [sum_range_succ]
      ring

include h

theorem word_memLp
    (hfL2 : ∀ j ≤ s, ∀ u : Fin j → _,
      MemLp (iteratedFieldDerivative u f) 2 liftMeasure) :
    MemLp (iteratedFieldDerivative v $ iteratedFieldDerivative w f) 2
      liftMeasure := by
  rcases iteratedFieldDerivative_comp_exists v w f with ⟨u, hu⟩
  simp_all

end EulerCylinderSobolev
open EulerCylinderSobolev

/-! Sobolev embedding for general smooth fields on R³, without Schwartz assumptions. -/

namespace EulerSmoothSobolev

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (s) (f : Domain 3 → F)

/-- Fourier H^n → L∞ embedding at the origin for a Schwartz function, with the H^n norm bounded by the L² norms
of the function (≤ B0) and of its pure n-th coordinate derivatives (≤ B); replaces EP1's `sobolevNorm_le_pure` +
`norm_apply_le_sobolevNorm` for the two embedding theorems below. -/
theorem fourier_embed {d} (n : ℕ) [NeZero d] C (c : ℕ → ℝ) (f : 𝓢(Domain d, F))
    (hw : ∀ ξ, besselWeight d n ξ ≤ C * (1 + ∑ i, ‖ξ i‖ ^ n))
    (hL : ∀ k ≤ n, ∀ i : Fin d, ‖(∂^{fun _ : Fin k ↦ single i (1:ℝ)} f).toLp 2‖ ≤ c k)
    (hs : (d : ℝ) < 2 * n := by norm_num) :
    ‖f 0‖ ≤ embeddingConstant d n hs * abs C * (c 0 + ((2 * π) ^ n)⁻¹ * d * c n) := by
  have hF k v ξ :
      ‖𝓕 (∂_{v}^[k] f) ξ‖ = (2 * π) ^ k * ‖inner ℝ ξ v‖ ^ k * ‖𝓕 f ξ‖ := by
    induction k
    all_goals simp (disch := fun_prop) [iterate_succ_apply', fourier_lineDerivOp_eq, norm_smul, abs_of_pos pi_pos, *]
    ring
  have h (i : Option $ Fin d) (_ : i ∈ univ) := ((i.elim (𝓕 f) fun i ↦ ((2 * π) ^ n)⁻¹ • 𝓕 (∂_{basisFun _ ℝ i}^[n] f)).memLp 2).norm
  rcases (memLp_finsetSum univ h).const_smul C with hG
  have h1 : ‖𝓕⁻ (𝓕 f) 0‖ ≤ _ := norm_fourier_apply_le_toLp_one _ _
  rcases reciprocal_weight_memLp d n hs with hW
  have h2 := toReal_mono (by finiteness) $ le_trans (eLpNorm_mono_real (f := (𝓕 f ·)) fun ξ ↦ ?_) $ eLpNorm_smul_le_mul_eLpNorm (r := 1) hG.1 hW.1
  rcases L2_sum_le h with h3
  rcases hL 0 bot_le 0 with h0
  simp only [eLpNorm_norm, ← norm_toLp, Option.elim, Fintype.sum_option, ← toLpCLM_apply (𝕜 := ℝ)] at h3 h2
  all_goals simp_all [eLpNorm_const_smul, abs_of_pos pi_pos, embeddingConstant, ← mul_sum, norm_smul, inner_single_right, ← sum_mul, besselWeight, neg_div]
  grw [h1, h2, h3, h0, hL n le_rfl]
  simp
  linarith
  rw [Real.rpow_neg]
  field_simp
  grw [hw]
  linarith
  positivity

/-- The sum of the actual L² norms of Fréchet derivatives through order `s`. -/
def tensorSobolevNorm :=
  ∑ j ∈ range (s+1), (eLpNorm (iteratedFDeriv ℝ j f) 2 volume).toReal

/-- The finite Leibniz coefficient for localizing an order `n` derivative (of the fixed unit bump, equal to one near
zero and independent of the function being estimated). -/
def unitBumpCoefficient := bumpCoeff EulerNoncompactTransport.spatialBump

/-- A fixed finite three-dimensional H² embedding constant. -/
def smoothEmbeddingConstant :=
  embeddingConstant 3 2 *
    (unitBumpCoefficient 0 + (2 * π)^(-2 : ℤ) * 3 * unitBumpCoefficient 2)

theorem smoothEmbeddingConstant_nonneg : 0 ≤ smoothEmbeddingConstant := by
  unfold smoothEmbeddingConstant embeddingConstant
  positivity

open EulerNoncompactTransport in
/-- Genuine H² to L∞ embedding for every smooth Hilbert-valued function on R³. -/
theorem smooth_pointwise_le_H2 (hf : ContDiff ℝ ∞ f)
    (hfL2 : ∀ j ≤ 2, MemLp (iteratedFDeriv ℝ j f) 2 volume)  x :
    ‖f x‖ ≤ smoothEmbeddingConstant * tensorSobolevNorm 2 f := by
  have := fourier_embed 2 1 (unitBumpCoefficient · * tensorSobolevNorm 2 f) ((spatialBump.hasCompactSupport.smul_right (f' := (f $ x + ·))).toSchwartzMap $ spatialBump.contDiff.smul $ by fun_prop) (by simp [besselWeight, norm_sq_eq]) fun n hn i ↦ by
    have hm j hj := (hfL2 j $ mem_range_succ_iff.1 hj).norm
    rcases memLp_finsetSum _ hm with hq
    grw [norm_toLp, toReal_mono ?_ $ le_of_le_of_eq (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := unitBumpCoefficient n)
      (.of_forall fun z ↦ ?_) 2) $ congrArg _ $ eLpNorm_comp_measurePreserving
        hq.1 $ measurePreserving_add_left volume x]
    simp
    gcongr
    simpa [tensorSobolevNorm] using L2_sum_le hm
    finiteness
    grw [iteratedLineDerivOp_eq_iteratedFDeriv, le_opNorm]
    simp
    apply le_trans $ norm_iteratedFDeriv_smul_le spatialBump.contDiff (by fun_prop) z _
    push_cast [unitBumpCoefficient, bumpCoeff, sum_mul]
    gcongr
    apply norm_iteratedFDeriv_le_seminorm ℝ (spatialBump.hasCompactSupport.toSchwartzMap _)
    simp [iteratedFDeriv_comp_add_left, abs_sum_of_nonneg]
    apply single_le_sum fun k _ ↦ norm_nonneg $ iteratedFDeriv ℝ k f _
    grind
    simp
  simp_all [spatialBump.eventuallyEq_one.eq_of_nhds, smoothEmbeddingConstant]
  linarith

variable (q s : ℕ) (f : Domain 3 → Domain q) (hf : ContDiff ℝ ∞ f)

/-- The physical tensor Sobolev norm for real Euclidean vector fields. -/
def realTensorSobolevNorm :=
  ∑ j ∈ range (s+1), (eLpNorm (iteratedFDeriv ℝ j f) 2 volume).toReal

include hf

/-- Real vector-valued H³ to C¹ on R³, for general smooth functions with actual L² derivatives. -/
theorem real_smooth_fderiv_le_H3
    (hfL2 : ∀ j ≤ 3, MemLp (iteratedFDeriv ℝ j f) 2 volume)  x :
    ‖fderiv ℝ f x‖ ≤ 9 * smoothEmbeddingConstant * realTensorSobolevNorm q 3 f := by
  rcases (contDiff_infty_iff_fderiv.1 hf).2 with hd
  have hT j i x :
      ‖iteratedFDeriv ℝ j (complexify q ∘ (fderiv ℝ f · $ single i 1)) x‖ ≤ ‖iteratedFDeriv ℝ j.succ f x‖ :=
    by
    grw [(complexify q).norm_iteratedFDeriv_comp_left $ by fun_prop, norm_iteratedFDeriv_clm_apply_const hd.contDiffAt]
    all_goals simp [norm_iteratedFDeriv_fderiv]
  grw [← norm_iteratedFDeriv_one, multilinear_norm_le_coordinate_sum]
  simp
  simp only [← (complexify q).norm_map]
  apply le_of_le_of_eq $ sum_le_sum fun w _ ↦ le_trans (smooth_pointwise_le_H2 _ (by fun_prop) (fun j hj ↦ (hfL2 _ $ by omega).of_le
        (ContDiff.continuous_iteratedFDeriv (n := ∞) (by simp) $ by fun_prop).aestronglyMeasurable
          $ .of_forall $ hT j _) x)
      $ mul_le_mul_of_nonneg_left (sum_le_sum fun j hj ↦ le_trans (toReal_mono (hfL2 _ $ by grind).eLpNorm_ne_top
      $ eLpNorm_mono $ hT j _) (single_le_sum (by simp) (by grind) :
        _ ≤ realTensorSobolevNorm q 3 f)) smoothEmbeddingConstant_nonneg
  simp [realTensorSobolevNorm]
  ring

end EulerSmoothSobolev

/-! Actual H⁶ multiplication on the three-dimensional cylinder. -/

/-! Real-valued forms of the cylinder Sobolev and multiplication estimates. -/

namespace EulerRealCylinder
end EulerRealCylinder

namespace EulerMollifierUniform

variable {a m} (w : Fin m → Fin 4) {f g : _ → Vector3}
  (hf : LiftSmooth f) (hg : LiftSmooth g)
include hf hg

theorem fieldDerivative_sub x :
    fieldDerivative a (fun y ↦ f y - g y) x =
      fieldDerivative a f x - fieldDerivative a g x :=
  DFunLike.congr_fun (fderiv_sub ((hf x).differentiable nofun 0) $ (hg x).differentiable nofun 0) a

theorem word_sub :
    iteratedFieldDerivative w (fun y ↦ f y - g y) =
      fun x ↦ iteratedFieldDerivative w f x - iteratedFieldDerivative w g x := by
  induction m
  all_goals simp [*, funext_iff, fieldDerivative_sub, iteratedFieldDerivative_smooth]

end EulerMollifierUniform

/-- The low-order tensor bound furnished by the cylinder embedding. -/
def EulerCylinderAlgebra.lowDerivativeConstant := 64 * 85 * cylinderEmbeddingConstant

/-! Real Euclidean vector wrappers for the actual cylinder Sobolev estimates. -/

namespace EulerStrongSmoothJet

open EulerPressureSpatialRegularity Lp

/-- A strong L² derivative agrees almost everywhere with a pointwise derivative.
The proof extracts an almost-everywhere convergent subsequence of the difference quotients. -/
theorem lp_derivative_ae (μ : Measure α) U {V : Lp F 2 μ}
    {u : ℝ → _}  v (hrep : ∀ t, U t =ᵐ[μ] u t)
    (hU : HasDerivAt U V 0) (hu : ∀ x, HasDerivAt (u · x) (v x) 0) :
    V =ᵐ[μ] v :=
  ((tendstoInMeasure_of_tendsto_Lp hU.tendsto_slope).congr_left fun _ ↦ (coeFn_smul _ _).trans $ ((coeFn_sub _ _).trans $ (hrep _).sub $ hrep 0).const_smul _).exists_seq_tendsto_ae'.elim fun _ ⟨hts, hlim⟩ ↦ hlim.mono fun x hx ↦ tendsto_nhds_unique hx $ (hu x).tendsto_slope.comp hts

variable {a} (U V : LiftL2) (f : LiftDomain → Vector3)
  (hrep : ⇑U =ᵐ[liftMeasure] f) (hf : LiftSmooth f)
include hrep hf

/-- Any strong translation derivative of a smooth representative is its classical derivative,
without compactness or a priori integrability of that classical derivative. -/
theorem translation_derivative_ae
    (hD : HasDerivAt (fun t ↦ translation (translationPath a t) U) V 0) :
    V =ᵐ[liftMeasure] fieldDerivative a f :=
  lp_derivative_ae _ _ _ (fun t ↦ (translation_ae _ U).trans
      $ (measurePreserving_translation _).quasiMeasurePreserving.ae_eq_comp hrep) hD
    fun x ↦ by
    convert! ((hf x).differentiable nofun _).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id 0).smul_const a) using 1
    simp [fieldDerivative]

end EulerStrongSmoothJet

section
variable [CompleteSpace F] [NormedSpace ℝ V] (s) {n} (hn : n ≤ s) (L : CLM F V) (hL : norm L ≤ 1) (f : _ → F)
  (hf : LiftSmooth f)
  (hfL2 : ∀ j ≤ s, ∀ w : Fin j → _, MemLp (iteratedFieldDerivative w f) 2 liftMeasure)

namespace EulerCylinderGraphTrace

open Set

open intervalIntegral in
theorem pointwise_H1_trace {f v : ℝ → F} {t} (hf : ∀ t, HasDerivAt f (v t) t) (hv : Continuous v) (ht : t ∈ Ico 0 (0 + period)) :
    ‖f t‖ ^ 2 ≤ 2 / period * (∫ s in 0..period, ‖f s‖ ^ 2) +
      2 * period * ∫ s in 0..period, ‖v s‖ ^ 2 := by
  have := continuous_iff_continuousAt.2 (hf · |>.continuousAt)
  have := period_pos.out
  set V := ∫ r in 0..period, ‖v r‖ with hV
  have h := integral_mono_on (μ := volume) this.le ?_ ?_ fun s hs ↦ show ‖f t‖ ^ 2 / 2 + 2 * period * V * ‖v s‖ ≤ ‖f s‖ ^ 2 + 2 * V ^ 2 + period ^ 2 * ‖v s‖ ^ 2 from ?_
  simp (disch := apply Continuous.intervalIntegrable
                 fun_prop) at h
  field_simp
  linarith
  any_goals apply Continuous.intervalIntegrable
            fun_prop
  have : ‖f t - f s‖ ≤ V := by
    rw [hV, ← integral_eq_sub_of_hasDerivAt (by simp [hf]) $ hv.intervalIntegrable _ _, integral_of_le this.le]
    exact le_trans norm_integral_le_integral_norm_uIoc $ setIntegral_mono_set
      hv.norm.integrableOn_Ioc (.of_forall $ by simp)
      (LE.le.eventuallyLE $ by grind)
  nlinarith [norm_le_insert' (f t) $ f s, norm_nonneg $ f t, sq_nonneg $ ‖f s‖ - V, sq_nonneg $ V - period * ‖v s‖]

include hf

/-- Pullback to any continuous phase graph preserves square integrability.
The estimate has no dependence on the phase frequency. -/
theorem graph_memLp_and_energy_bound (hfL2 : MemLp f 2 liftMeasure)
    (hdL2 : MemLp (fieldDerivative (0, 1) f) 2 liftMeasure)
     θ (ht : Continuous θ) :
    MemLp (fun x ↦ f (x, θ x)) 2 volume ∧
      (∫ x, ‖f (x, θ x)‖ ^ 2) ≤
        2 / period * (∫ z, ‖f z‖ ^ 2 ∂liftMeasure) +
        2 * period * ∫ z, ‖fieldDerivative (0, 1) f z‖ ^ 2
          ∂liftMeasure := by
  rcases smoothField_continuous f hf with hc
  rcases hfL2.norm.integrable_sq with hfint
  rcases hdL2.norm.integrable_sq with hdint
  rcases hfint.integral_prod_left.const_mul $ 2 / period with h1
  rcases hdint.integral_prod_left.const_mul $ 2 * period with h2
  rcases h1.add h2 with h
  rcases hf 0 with h0
  have := h0.continuous_fderiv nofun
  use (memLp_two_iff_integrable_sq_norm $ by fun_prop).2 $ h.mono' (by fun_prop) ?hb
  apply le_of_le_of_eq $ le_trans (le_norm_self _) $ norm_integral_le_of_norm_le h ?hb
  rw [integral_add' h1 h2, integral_const_mul, integral_const_mul, integral_integral hfint,
    integral_integral hdint]
  rfl
  filter_upwards with x
  simpa [← AddCircle.intervalIntegral_preimage period 0, localFieldLift, fieldDerivative, ← fderiv_localFieldLift_shift] using pointwise_H1_trace
    (fun t ↦ (h0.differentiable nofun _).hasFDerivAt.comp_hasDerivAt t (hasFDerivAt_prodMk_right x t).hasDerivAt)
    (by fun_prop)
    (equivIco period 0 $ θ x).2

end EulerCylinderGraphTrace

omit [CompleteSpace F]

namespace EulerVectorCylinder

open EulerRealCylinder Complex

variable {s} in
include hn hf hfL2 in
theorem postcomp_word_memLp (w : Fin n → _) :
    MemLp (iteratedFieldDerivative w $ L ∘ f) 2 liftMeasure :=
  iteratedFieldDerivative_postcomp L w f hf ▸ L.comp_memLp' (hfL2 n hn w)

include hL hf hfL2 in
theorem postcomp_sobolevNorm_le :
    liftSobolevNorm s (L ∘ f) ≤ liftSobolevNorm s f :=
  by
  unfold liftSobolevNorm
  gcongr
  apply (hfL2 n _ w).eLpNorm_ne_top
  grind
  rw [iteratedFieldDerivative_postcomp L w f hf]
  apply eLpNorm_mono
  intro x
  simpa using L.le_of_opNorm_le hL _

/-- The actual real H³ to L∞ embedding on the cylinder. -/
theorem _root_.EulerRealCylinder.real_cylinder_pointwise_le_H3 {f : _ → ℝ} (hf : LiftSmooth f)
    (hfL2 : ∀ j ≤ 3, ∀ w : Fin j → _,
      MemLp (iteratedFieldDerivative w f) 2 liftMeasure) x :
    ‖f x‖ ≤ cylinderEmbeddingConstant * liftSobolevNorm 3 f := by
  rcases postcomp_smooth ofRealCLM f hf with hg
  have := fourier_embed 3 _ (bumpCoefficient · * (√6 * liftSobolevNorm 3 f)) (localBump.hasCompactSupport.smul_right.toSchwartzMap $ localBump.contDiff.smul $ euclideanLift_smooth _ hg x) (fun ξ ↦ by
    grw [besselWeight, (by nlinarith [norm_nonneg ξ] : 1 + norm ξ ^ 2 ≤ (1 + norm ξ) ^ 2),
      ← Real.rpow_natCast_mul, norm_le_sum_coordinates]
    convert pow_sum_le_card_mul_sum_pow (s := univ) (f := cons 1 (‖ξ ·‖))
      ?_ 2 using 2
    all_goals norm_num [sum_univ_succ, forall_fin_succ]
    positivity) fun n hn i ↦ by
    have hr n hn := memLp_finsetSum univ fun w _ ↦ (hfL2 n (mem_range_succ_iff.1 hn) w).norm
    rcases memLp_finsetSum _ hr with hq
    rcases (euclideanCover_fundamental_measurePreserving 0).measurable with hm
    rw [norm_toLp, ← eLpNorm_restrict_eq_of_support_subset]
    · grw [toReal_mono ?_ $ le_trans (eLpNorm_mono_measure _ chartSupport_measure_le)
        $ le_of_le_of_eq (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := bumpCoefficient n) (.of_forall fun z ↦ by
          grw [iteratedLineDerivOp_eq_iteratedFDeriv, le_opNorm]
          simp
          apply le_trans $ norm_iteratedFDeriv_smul_le localBump.contDiff
            (euclideanLift_smooth _ hg x) z _
          push_cast [bumpCoefficient, bumpCoeff, sum_mul]
          gcongr
          apply norm_iteratedFDeriv_le_seminorm ℝ (localBump.hasCompactSupport.toSchwartzMap _)
          grw [euclideanLift_tensor_norm_le _ _ hg]
          simp [euclideanLift, localFieldLift, add_comm, iteratedFieldDerivative_postcomp ofRealCLM _ f hf]
          grw [← le_abs_self]
          apply single_le_sum (f := (∑ w : Fin · → _, ‖iteratedFieldDerivative w f _‖)) $ by
            intros
            positivity
          grind
          simp) 2)
          $ congrArg _ $ eLpNorm_comp_measurePreserving (hq.1.smul_measure _)
              $ ((measurePreserving_translation x).smul_measure 6).comp ⟨hm, by
                simp [Measure.map_finset_sum' hm.aemeasurable,
                  (euclideanCover_fundamental_measurePreserving _).map_eq]⟩]
      all_goals simp [eLpNorm_smul_measure_of_ne_top, ← toReal_rpow, ← Nat.cast_smul_eq_nsmul ENNReal, sqrt_eq_rpow]
      gcongr
      exact le_trans (L2_sum_le hr)
        $ sum_le_sum fun n hn ↦ by simpa [← norm_eq_abs] using L2_sum_le fun w _ ↦ (hfL2 n (by grind) w).norm
      finiteness
    grw [subset_tsupport, tsupport_iteratedLineDerivOp_subset]
    exact (tsupport_smul_subset_left _ _).trans_eq localBump.tsupport_eq
  simp_all [localBump.eventuallyEq_one.eq_of_nhds, euclideanLift, localFieldLift, -coordinateEquiv_apply, cylinderEmbeddingConstant, sqrt_eq_rpow]
  linarith

variable (q) (i : Fin q)

/-- A coordinate projection on a real Euclidean target, of operator norm at most one. -/
def coordinate : CLM (Domain q) ℝ := proj i

theorem coordinate_norm_le : ‖coordinate q i‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simpa [coordinate] using PiLp.norm_apply_le x i

/-- H³ controls the pointwise norm of a genuine real Euclidean cylinder field. -/
theorem vector_cylinder_pointwise_le_H3 (f : _ → Domain q) (hf : LiftSmooth f)
    (hfL2 : ∀ j ≤ 3, ∀ w : Fin j → _,
      MemLp (iteratedFieldDerivative w f) 2 liftMeasure)  x :
    ‖f x‖ ≤ q * cylinderEmbeddingConstant * liftSobolevNorm 3 f :=
  by
  grw [norm_le_sum_coordinates]
  apply le_of_le_of_eq $ sum_le_sum fun i _ ↦
    le_trans (real_cylinder_pointwise_le_H3 (postcomp_smooth _ f hf)
      (fun j hj ↦ postcomp_word_memLp hj _ f hf hfL2) x) $ mul_le_mul_of_nonneg_left
        (postcomp_sobolevNorm_le 3 _ (coordinate_norm_le q i) f hf hfL2) cylinderEmbeddingConstant_nonneg
  simp
  ring

end EulerVectorCylinder

end

/-! Genuine approximate identities for the lifted L² translation representation. -/

namespace EulerCylinderMollifier

open EulerNoncompactTransport ContDiffBump LinearIsometry

variable (n a f)

/-- Actual cylinder translations act strongly continuously on L². -/
theorem translation_continuous :
    Continuous (translation · f) :=
  continuous_const.compMeasurePreservingLp
    (ContinuousMap.continuous_of_continuous_uncurry ContinuousMap.addRight $ continuous_snd.add continuous_fst)
    measurePreserving_translation ofNat_ne_top

/-- The actual L² translation orbit in Euclidean covering coordinates. -/
def orbit (x : Domain 4) : LiftL2 :=
  translation (euclideanCover x) f

theorem orbit_continuous : Continuous $ orbit f :=
  (translation_continuous f).comp $ by
    unfold euclideanCover coveringMap
    fun_prop

/-- A normalized approximate-identity bump with radii tending to zero. -/
def mollifierBump : ContDiffBump (0 : Domain 4) :=
  ⟨cutoffScale n, 2 * cutoffScale n, cutoffScale_pos n, lt_two_mul_self $ cutoffScale_pos n⟩

/-- Bochner convolution of the actual L² orbit with the smooth approximate identity. -/
def smoothOrbit : Domain 4 → LiftL2 :=
  convolution ((mollifierBump n).normed volume) (orbit f) (.lsmul ℝ ℝ) volume

/-- The actual L² mollification; its expected representative is the classical periodic convolution. -/
def mollify : LiftL2 := smoothOrbit n f 0

/-- These actual smoothings converge strongly in the genuine cylinder L² space. -/
theorem mollify_tendsto :
    Tendsto (mollify · f) atTop $ 𝓝 f := by
  simpa [mollify, smoothOrbit, show orbit f 0 = f from translation_zero f] using
    convolution_tendsto_right_of_continuous
      (by simpa [mollifierBump] using cutoffScale_tendsto.const_mul 2) (orbit_continuous f) 0

theorem kernel_orbit_integrable :
    Integrable fun y ↦ (mollifierBump n).normed volume y • orbit f (-y) :=
  ((mollifierBump n).continuous_normed.smul $ (orbit_continuous f).comp
    continuous_neg).integrable_of_hasCompactSupport (mollifierBump n).hasCompactSupport_normed.smul_right

/-- Mollification produces C∞ vectors for the genuine L² translation representation. -/
theorem mollify_orbit_contDiff :
    ContDiff ℝ ∞ $ orbit $ mollify n f := by
  convert (mollifierBump n).hasCompactSupport_normed.contDiff_convolution_left (.lsmul ℝ ℝ)
    (mollifierBump n).contDiff_normed (orbit_continuous f).locallyIntegrable
  ext1 x
  simp [orbit, mollify, smoothOrbit, convolution_def, ← integral_comp_comm, translation_add]
  rfl
  all_goals infer_instance

/-- The bounded L² approximate-identity operator (the linear averaging map of the smooth compact kernel),
with operator norm at most one. -/
def mollifierOperator : CLEnd LiftL2 :=
  LinearMap.mkContinuous ⟨⟨mollify n, fun f g ↦ by
    simpa [mollify, smoothOrbit, convolution_def, orbit] using
      integral_add (kernel_orbit_integrable n f) $ kernel_orbit_integrable n g⟩,
    fun c f ↦ by simp [mollify, smoothOrbit, convolution_def, orbit, integral_smul]⟩ 1 fun f ↦ le_of_le_of_eq (norm_integral_le_integral_norm _) $ by
    simp [orbit, norm_smul, abs_of_nonneg, nonneg_normed, integral_mul_const, integral_normed]

/-- The averaging operator commutes with every actual spatial or angular translation. -/
theorem mollify_translation :
    translation a (mollify n f) = mollify n (translation a f) := by
  simp [mollify, smoothOrbit, convolution_def, ← integral_comp_comm, orbit, translation_add, add_comm]

end EulerCylinderMollifier

/-! Classical smooth cylinder representatives obtained by Euclidean mollification. -/

/-! Actual classical smooth representatives of the strong L² cylinder mollifiers. -/

namespace EulerMollifierRepresentative

open EulerCylinderMollifier Lp ContinuousLinearMap Measure PiLp

variable (n) (U : LiftL2)

/-- The concrete classical convolution representing the Bochner L² mollifier. -/
def smoothMollifier :=
  cylinderConvolution (mollifierBump n) U

/-- The smooth convolution and the Bochner convolution are the same almost everywhere. -/
theorem mollify_ae_smoothMollifier :
    mollify n U =ᵐ[liftMeasure]
      smoothMollifier n U := by
  rcases Lp.stronglyMeasurable U with hU
  have hk K (hK : liftMeasure K < ⊤) : Integrable _
      $ volume.prod $ liftMeasure.restrict K :=
    ⟨((mollifierBump n).continuous_normed.fst'.stronglyMeasurable.smul $ hU.comp_measurable
        $ measurable_snd.sub $ (euclideanCover_fundamental_measurePreserving 0).measurable.comp measurable_fst).aestronglyMeasurable, lt_of_le_of_lt (lintegral_prod_le _) $ by
      simp [enorm_smul, lintegral_const_mul', ← eLpNorm_one_eq_lintegral_enorm]
      apply lt_of_le_of_lt (lintegral_mono fun y ↦ mul_le_mul_right (le_trans (eLpNorm_le_eLpNorm_mul_rpow_measure_univ one_le_two (hU.comp_measurable $ measurable_sub_const _).aestronglyMeasurable) $ mul_le_mul_left (le_of_le_of_eq (eLpNorm_mono_measure _ restrict_le_self) $ eLpNorm_comp_measurePreserving
                  hU.aestronglyMeasurable $ measurePreserving_translation $ -euclideanCover y) _) _)
      norm_num
      rw [lintegral_mul_const']
      apply mul_lt_top (mollifierBump n).integrable_normed.2
      all_goals finiteness⟩
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun K _ hK ↦
    integrableOn_Lp_of_measure_ne_top _ one_le_two hK.ne)
    fun K _ hK ↦ (hk K hK).integral_prod_right
  intro K hs hK
  have h (g : LiftL2) : lpPairing _ 2 2 (lsmul ℝ ℝ)
      (indicatorConstLp 2 hs hK.ne 1) g = ∫ x in K, g x ∂liftMeasure := by
    rw [lpPairing_eq_integral, ← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards [@indicatorConstLp_coeFn _ ℝ _ 2 _ _ _ hs hK.ne 1]
    simp_all [Set.indicator]
  simp [mollify, smoothOrbit, convolution_lsmul]
  simp_rw [← h, ← integral_comp_comm _ $ kernel_orbit_integrable .., h]
  exact (integral_congr_ae $ .of_forall fun y ↦ integral_congr_ae $ ae_restrict_of_ae $ (coeFn_smul _ _).trans $ (translation_ae _ U).const_smul _).trans $ integral_integral_swap $ hk K hK

/-- Every strong L² mollifier has an actual C∞ representative on the cylinder. -/
theorem smoothMollifier_smooth :
    LiftSmooth (smoothMollifier n U) :=
  coveringMap_isOpenQuotient.surjective.forall.2 fun z ↦
    ((mollifierBump n).hasCompactSupport_normed.contDiff_convolution_left
    (lsmul ℝ ℝ) (mollifierBump n).contDiff_normed fun x ↦
      have : Fact $ volume (ball x 1) < ⊤ := ⟨measure_ball_lt_top⟩
      ⟨_, ball_mem_nhds x one_pos, (((Lp.memLp U).comp_measurePreserving
        $ euclideanCover_fundamental_measurePreserving $ x 0 - 1).mono_measure $ restrict_mono_set _ fun z ↦ by
          grind [dist_apply_le z x 0, Real.dist_eq, mem_ball, period, two_le_pi]).integrable one_le_two⟩).comp
      $ coordinateEquiv.symm.contDiff.comp $ contDiff_const.add contDiff_id

end EulerMollifierRepresentative

/-! Quantitative endpoint selection in the activation step, equations (26)–(27). -/

section
variable [InnerProductSpace ℝ E] [CompleteSpace E]

namespace EulerLagrangian
open ContinuousLinearMap

variable (f : E → ℝ) (X)

/-- The unforced Euler momentum residual, with space-time derivative and the
canonical real gradient. -/
def momentumResidual (u : ℝ × E → E) (p : ℝ × E → ℝ) (z : ℝ × E) :=
  fderiv ℝ u z (1, u z) + gradient (fun x ↦ p (z.1, x)) z.2

theorem gradient_add  g  x
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x := by
  simp [gradient, fderiv_fun_add hf hg]

theorem gradient_pullback {F : CLEnd E}  x
    (hX : HasFDerivAt X F x) (hf : DifferentiableAt ℝ f $ X x) :
    gradient (f ∘ X) x = adjoint F (gradient f $ X x) :=
  ext_inner_right ℝ $ by
    simp [adjoint_inner_left, fderiv_comp x hf hX.differentiableAt, hX.fderiv]

theorem gradient_pullback_inverse (F : CLEquiv E E)  x
    (hX : HasFDerivAt X F.toContinuousLinearMap x)
    (hf : DifferentiableAt ℝ f $ X x) :
    gradient f (X x) = F.symm.toContinuousLinearMap.adjoint (gradient (f ∘ X) x) :=
  ext_inner_right ℝ $ by
    simp [adjoint_inner_left, gradient_pullback f X x hX hf]

end EulerLagrangian

namespace EulerGraphPullback

variable (κ k : ℝ) (m : E)

/-- The linear graph carrying the oscillating phase. -/
def graphMap  :=
  (ContinuousLinearMap.id ℝ E).prod $ k • toDual ℝ E m

/-- The constant lifted differential direction associated with a spatial vector. -/
def liftedDirection  :=
  (κ • ContinuousLinearMap.id ℝ E).prod $ toDual ℝ E m

theorem graphMap_apply  v : graphMap k m v = (v, k * inner ℝ m v) := rfl

theorem liftedDirection_apply  v :
    liftedDirection κ m v = (κ • v, inner ℝ m v) := rfl

/-- A smooth vector field with symmetric derivative has a genuine smooth scalar potential. -/
theorem smooth_gradient_potential v (hv : ContDiff ℝ ∞ v)
    (hsymm : ∀ x a b, ⟪fderiv ℝ v x a, b⟫ = ⟪fderiv ℝ v x b, a⟫) :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ ∀ x, gradient p x = v x := by
  rcases (toDual ℝ E).contDiff.comp hv with hw
  rcases convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hw.contDiffOn.differentiableOn nofun) $ by
      intros
      rw [LinearIsometryEquiv.comp_fderiv]
      apply hsymm with ⟨p, hp⟩
  rcases funext (hp · trivial |>.fderiv) with hpf
  use p, contDiff_infty_iff_fderiv.2 ⟨(hp · trivial |>.differentiableAt), hpf ▸ hw⟩
  simp [gradient, hpf]

end EulerGraphPullback
end
