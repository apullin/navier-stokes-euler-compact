import PDE.FourierElliptic.VectorCalculus
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Solenoidal L² spaces and Lp calculus on ℝ³

Finite metric energies, the cutoff-curl dual estimate, the solenoidal subspace of `L²(ℝ³)` defined
by orthogonality to gradients (with its weak-divergence characterization), and Lp dominated
convergence, derivative bundling, parameter integrals and finite tensor reconstruction.
-/

noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset

section
variable {E Q V W X ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [MeasurableSpace X]

open EulerSmoothLimit EulerVectorCalculus InnerProductSpace Topology

-- Merged_MetricHeatEnergy
open EulerCylinderSobolev in
theorem EulerMetricHeatEnergy.standardDirection_norm i : ‖standardDirection i‖ = 1 := by
  cases i using Fin.cases
  all_goals simp

-- Merged_FiniteMetricEnergy
namespace EulerFiniteMetricEnergy
open Fintype Real

variable {H} [Fintype ι] [NormedAddCommGroup H] (v : ι → H)

def familySquaredNorm := ∑ i, ‖v i‖ ^ 2

def familyNorm := √(familySquaredNorm v)

theorem familySquaredNorm_nonneg : 0 ≤ familySquaredNorm v := by
  unfold familySquaredNorm
  positivity

theorem familyNorm_sq : familyNorm v ^ 2 = familySquaredNorm v :=
  sq_sqrt $ familySquaredNorm_nonneg v

/-- The root-of-squares norm is bounded by the sum of component norms. -/
theorem familyNorm_le_sum_norm : familyNorm v ≤ ∑ i, ‖v i‖ :=
  sqrt_le_iff.2 ⟨by positivity, sum_sq_le_sq_sum_of_nonneg $ by simp⟩

/-- The reverse finite-dimensional comparison has only the fixed square-root cardinality loss. -/
theorem sum_norm_le_card_sqrt_familyNorm :
    (∑ i, ‖v i‖) ≤ √(card ι) * familyNorm v := by
  simpa [familyNorm, familySquaredNorm] using sum_mul_le_sqrt_mul_sqrt univ 1 _

variable [InnerProductSpace ℝ H] (K : CLEnd H) (v : ι → H)

def familyEnergy := ∑ i, ⟪K (v i), v i⟫

def familyMetricNorm := √(familyEnergy K v)

variable (c) (hK : ∀ u, c ^ 2 * norm u ^ 2 ≤ ⟪K u, u⟫)
include hK
theorem familyEnergy_coercive :
    c ^ 2 * familySquaredNorm v ≤ familyEnergy K v :=
  le_of_eq_of_le (mul_sum ..) $ sum_le_sum fun _ _ ↦ hK _

theorem familyMetricNorm_lower :
    c * familyNorm v ≤ familyMetricNorm K v :=
  le_sqrt_of_sq_le $ by
    rw [mul_pow, familyNorm_sq]
    exact familyEnergy_coercive K v c hK

end EulerFiniteMetricEnergy

open MeasureTheory ENNReal ContinuousLinearMap Lp

-- Merged_MeanCutoffCurlBound
namespace EulerMeanCutoffCurl

/-! A genuine ordinary-space cutoff-curl dual estimate. All spatial norms and
integrals in this file use Lebesgue measure on Euclidean three-space. -/

/-- Curl of a vector-valued field, using the existing coordinate curl. -/
def vectorCurl (f : Space → Space) :=
  curl fun i x ↦ f x i

/-- The fixed homogeneous Sobolev constant for dimension three and exponent two. -/
def sobolevConstant :=
  eLpNormLESNormFDerivOfEqInnerConst (volume : Measure Space) 2

/-- Hölder's inequality for the product of the pointwise norms, in real-valued Lp norms. -/
theorem lpNorm_norm_mul_le {E F} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : Space → E} {g : Space → F} {p q r} [HolderTriple p q r]
    (hf : MemLp f p volume) (hg : MemLp g q volume) :
    lpNorm (fun x ↦ ‖f x‖ * ‖g x‖) r volume ≤ lpNorm f p volume * lpNorm g q volume := by
  simpa [toReal_eLpNorm, hf.1.norm.fun_mul hg.1.norm, hf.1, hg.1] using toReal_mono
    (by finiteness) $ eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm
      hf.1 hg.1 (‖·‖ * ‖·‖) 1 $ by simp

/-- The L³ cutoff derivative norm can equivalently be written using its actual gradient. -/
theorem lpNorm_gradient_eq_fderiv (ψ : Space → ℝ) (hp : ContDiff ℝ ∞ ψ) :
    lpNorm (gradient ψ) 3 volume = lpNorm (fderiv ℝ ψ) 3 volume := by
  rw [← lpNorm_norm]
  simp [gradient, (hp.continuous_fderiv $ by simp).aestronglyMeasurable]
  unfold gradient
  fun_prop

/-- A dimension-only constant, independent of the cutoff, test field, and support radii. -/
def cutoffCurlConstant := 6 * (1 + (sobolevConstant : ℝ))

theorem cutoffCurlConstant_pos : 0 < cutoffCurlConstant := by
  unfold cutoffCurlConstant
  positivity

end EulerMeanCutoffCurl

-- Merged_MeanSolenoidalSpace
namespace EulerMeanSolenoidal
open Submodule

/-!
# The ordinary three-dimensional solenoidal space for the mean inverse

This is the actual Lebesgue L² space on R³. Its solenoidal subspace is defined
by orthogonality to genuine compactly supported smooth gradients, and the weak
divergence test characterization is proved. The projected coefficient inverse
below acts on this space, rather than on the lifted cylinder used by the
oscillatory correction construction.
-/

abbrev L2 := Lp Space 2 (volume : Measure Space)

variable {φ : Space → ℝ}
theorem contDiff_gradient (hf : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (gradient φ) := (toDual ℝ Space).symm.contDiff.comp $ by fun_prop

theorem compactSupport_gradient (hf : HasCompactSupport φ) :
    HasCompactSupport $ gradient φ :=
  (hf.fderiv _).comp_left $ map_zero _

theorem gradient_memLp (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    MemLp (gradient φ) 2  volume :=
  (contDiff_gradient hs).continuous.memLp_of_hasCompactSupport $ compactSupport_gradient hc
variable (φ) (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ)
def testGradient  :=
  (gradient_memLp hc hs).toLp $ gradient φ

theorem testGradient_ae : testGradient φ hc hs =ᵐ[volume] gradient φ :=
  MemLp.coeFn_toLp _

def gradientGenerators : Set L2 :=
  {g | ∃ φ : Space → ℝ, HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧
    g =ᵐ[volume] gradient φ}

def gradientSpace :=
  (span ℝ gradientGenerators).topologicalClosure

theorem gradientSpace_closed : IsClosed (gradientSpace : Set L2) :=
  isClosed_topologicalClosure _

instance : CompleteSpace gradientSpace := gradientSpace_closed.completeSpace_coe

def solenoidalSpace : Submodule ℝ L2 := gradientSpace.orthogonal

instance : CompleteSpace solenoidalSpace :=
  instOrthogonalCompleteSpace _

theorem testGradient_mem : testGradient φ hc hs ∈ gradientSpace :=
  le_topologicalClosure _ $ subset_span ⟨φ, hc, hs, testGradient_ae ..⟩

theorem weak_divergence_test {u} (hu : u ∈ solenoidalSpace)
    (φ : Space → ℝ) (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    ∫ x, ⟪gradient φ x, u x⟫ = 0 :=
  .trans (integral_congr_ae $ .comp₂ (testGradient_ae ..) _ .rfl).symm $ hu _ $ testGradient_mem φ hc hs

/-- Orthogonality is equivalent to the ordinary distributional divergence test. -/
theorem mem_solenoidal_iff {u} (hu : ∀ φ : Space → ℝ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∫ x, ⟪gradient φ x, u x⟫ = 0) : u ∈ solenoidalSpace :=
  topologicalClosure_minimal _ (span_le.2 $ by rintro g ⟨φ, hc, hs, hg⟩
                                               exact (integral_congr_ae $ .comp₂ hg _ .rfl).trans $ hu φ hc hs) $ isClosed_ker $ (innerSL ℝ).flip u

def solenoidalProjection  := solenoidalSpace.starProjection

theorem solenoidalProjection_mem u :
    solenoidalProjection u ∈ solenoidalSpace := starProjection_apply_mem _ u

theorem solenoidalProjection_apply_norm_le u : ‖solenoidalProjection u‖ ≤ norm u :=
  norm_starProjection_apply_le _ u

/-- The pressure component of the ordinary Helmholtz decomposition. -/
theorem sub_solenoidalProjection_mem_gradient u :
    u - solenoidalProjection u ∈ gradientSpace :=
  orthogonal_orthogonal gradientSpace ▸ sub_starProjection_mem_orthogonal u

theorem solenoidalProjection_eq_zero_iff {u} :
    solenoidalProjection u = 0 ↔ u ∈ gradientSpace :=
  orthogonal_orthogonal gradientSpace ▸ starProjection_apply_eq_zero_iff _

theorem pressure_pairing_zero {p u} (hp : p ∈ gradientSpace)
    (hu : u ∈ solenoidalSpace) : inner ℝ p u = 0 := hu p hp

section
variable (u : Space → Space) (hu : ContDiff ℝ ∞ u)
include hu
/-- Classical integration by parts against a compact smooth test, on R³. -/
theorem gradient_test_integration_by_parts φ
    (hc : HasCompactSupport φ) (hs : ContDiff ℝ ∞ φ) :
    (∫ x, ⟪gradient φ x, u x⟫) = -∫ x, φ x * divergence u x := by
  have hui := contDiff_euclidean.1 hu
  have hi1 i : Integrable _ volume :=
    ((contDiff_partialDerivative φ hs i).continuous.fun_mul (hui i).continuous).integrable_of_hasCompactSupport
        $ (hc.fderiv_apply _ _).mul_right
  have hi2 i : Integrable _ volume :=
    (hs.continuous.fun_mul (contDiff_partialDerivative _ (hui i) i).continuous).integrable_of_hasCompactSupport
      hc.mul_right
  simp [inner, (by simp [inner, partialDerivative, ← inner_gradient_left] : ∀ x i, gradient φ x i = partialDerivative φ i x), mul_comm, divergence_eq_coordinate_sum, mul_sum, ← fderiv_coordinate, hu.differentiable nofun _, ← partialDerivative.eq_1, integral_finsetSum, hi1, hi2]
  simp [partialDerivative, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hi1 _) $ hi2 _, (hs.continuous.fun_mul (hui _).continuous).integrable_of_hasCompactSupport hc.mul_right, hs.differentiable nofun _, (hui _).differentiable nofun _]

variable {u} in
/-- A classical divergence-free L² field lies in the actual closed mean space. -/
theorem smooth_mem_solenoidal (hLp : MemLp u 2 volume)
    (hdiv : ∀ x, divergence u x = 0) : hLp.toLp u ∈ solenoidalSpace :=
  mem_solenoidal_iff fun φ hc hs ↦ by
    rw [integral_congr_ae $ .comp₂ .rfl _ hLp.coeFn_toLp, gradient_test_integration_by_parts u hu φ hc hs]
    simp_all
end

/-- In particular, every smooth L² curl is solenoidal in the ordinary space. -/
theorem curl_mem_solenoidal {ψ}
    (hp' : ∀ i, ContDiff ℝ ∞ $ ψ i)
    (hLp : MemLp (curl ψ) 2 volume) :
    hLp.toLp (curl ψ) ∈ solenoidalSpace :=
  smooth_mem_solenoidal (contDiff_curl ψ hp') hLp $ divergence_curl ψ hp'

variable [NormedSpace ℝ V] (a b) (u : Lp V 2 (volume : Measure Space))
def translation : LIsom (Lp V 2 (volume : Measure Space)) (Lp V 2 (volume : Measure Space)) :=
  compMeasurePreservingₗᵢ ℝ (· + a)
    $ measurePreserving_add_right _ a

theorem translation_ae :
    translation a u =ᵐ[volume] fun x ↦ u $ x + a :=
  coeFn_compMeasurePreserving ..

theorem translation_add :
    translation a (translation b u) = translation (a + b) u :=
  Subtype.ext $ by simp [translation, ← AEEqFun.compMeasurePreserving_comp]

@[simp] theorem translation_zero : translation 0 u = u :=
  ext $ (translation_ae 0 u).trans $ by simp

theorem translation_solenoidal_mem {u} (hu : u ∈ solenoidalSpace) :
    translation a u ∈ solenoidalSpace :=
  mem_solenoidal_iff fun φ hc hs ↦ (integral_congr_ae $ (translation_ae a u).mono fun x hx ↦ by simp [hx, fderiv_comp_add_right]).trans $
    (integral_add_right_eq_self _ a).trans $ weak_divergence_test hu (φ $ · + -a) (hc.comp_homeomorph $ .addRight _) $ by fun_prop

theorem solenoidalProjection_translation u :
    translation a (solenoidalProjection u) = solenoidalProjection (translation a u) :=
  .symm $ eq_starProjection_of_mem_of_inner_eq_zero (translation_solenoidal_mem a $ solenoidalProjection_mem u) fun w hw ↦ by
    rw [← map_sub, ← translation_zero w, ← add_neg_cancel a, ← translation_add, LinearIsometry.inner_map_map]
    exact translation_solenoidal_mem _ hw _ $ sub_solenoidalProjection_mem_gradient u

theorem measurePreserving_reflection :
    MeasurePreserving (-·) (volume : Measure Space) volume :=
  Measure.measurePreserving_neg volume

def reflection : LIsom L2 L2 :=
  compMeasurePreservingₗᵢ ℝ (-·) measurePreserving_reflection

theorem reflection_ae u : reflection u =ᵐ[volume] fun x ↦ u $ -x :=
  coeFn_compMeasurePreserving ..

@[simp] theorem reflection_involutive u : reflection (reflection u) = u :=
  Subtype.ext $ by simp [reflection, ← AEEqFun.compMeasurePreserving_comp]

/-- The two signs in the derivative of `-f(-x)` cancel. -/
theorem fderiv_neg_reflect {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : Space → F) x :
    fderiv ℝ (fun y ↦ -f (-y)) x = fderiv ℝ f (-x) := by
  simpa [neg_eq_iff_eq_neg] using fderiv_comp_smul (f := f) (-1 : ℝ)

theorem reflection_solenoidal_mem {u} (hu : u ∈ solenoidalSpace) :
    reflection u ∈ solenoidalSpace :=
  mem_solenoidal_iff fun φ hc hs ↦ (integral_congr_ae $ (reflection_ae u).mono fun x hx ↦ by simp only [hx, gradient, fderiv_neg_reflect, neg_neg]).trans $
    (integral_neg_eq_self _ _).trans $ weak_divergence_test hu (fun x ↦ -φ (-x)) (hc.comp_homeomorph $ .neg _).neg $ by fun_prop

end EulerMeanSolenoidal

-- Merged_LpDominatedConvergence

/-! Dominated convergence in genuine L², also for Banach-valued representatives. -/

namespace EulerLpConvergence

open Filter

variable (μ : Measure X) {f g : X → V}

theorem lpNorm_two_sq (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ^2 = ∫ x, ‖f x‖^2 ∂μ := by
  simp [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ofNat_ne_top hf]
  exact Real.rpow_inv_natCast_pow (by positivity) two_ne_zero

theorem norm_sq_eq_integral (u : Lp V 2 μ) : norm u^2 = ∫ x, ‖u x‖^2 ∂μ := by
  simp [Lp.norm_def, toReal_eLpNorm, lpNorm_two_sq, Lp.aestronglyMeasurable]

theorem eLpNorm_toReal_le_mul {W} [NormedAddCommGroup W]
    {f : X → V} {g : X → W} (hg : MemLp g 2 μ) {c} (hc : 0 ≤ c)
    (hfg : ∀ᵐ x ∂μ, ‖f x‖ ≤ c*‖g x‖) :
    (eLpNorm f 2 μ).toReal ≤ c*(eLpNorm g 2 μ).toReal := by
  simpa [hc] using
    toReal_mono (by finiteness)
      $ eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfg 2

theorem eLpNorm_toReal_add_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :

    (eLpNorm (f+g) 2 μ).toReal ≤ (eLpNorm f 2 μ).toReal + (eLpNorm g 2 μ).toReal :=
  toReal_le_add (eLpNorm_add_le hf.1 hg.1 one_le_two) hf.eLpNorm_ne_top hg.eLpNorm_ne_top

/-- Domination of literal representatives controls convergence of their actual L² classes. -/
theorem tendsto_of_dominated {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {U} (v : Lp V 2 μ) {F : ι → X → V} g
    (hU : ∀ i, U i =ᵐ[μ] F i) (hv : v =ᵐ[μ] g)
    {M} (hM : MemLp M 2 μ)
    (hbound : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖F i x - g x‖ ≤ M x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (F · x) l $ 𝓝 $ g x) :
    Tendsto U l (𝓝 v) := by
  have h i := (coeFn_sub ..).trans $ (hU i).sub hv
  simpa [tendsto_iff_norm_sub_tendsto_zero] using ((tendsto_integral_filter_of_dominated_convergence
      _ (.of_forall fun i ↦ ((Lp.aestronglyMeasurable _).congr $ h i).norm.pow 2) (hbound.mono fun i hi ↦ hi.mono fun x hx ↦ by simp
                                                                                                                                gcongr) hM.integrable_sq $ hlim.mono fun x hx ↦ (tendsto_iff_norm_sub_tendsto_zero.1 hx).pow 2).congr fun i ↦ symm ((norm_sq_eq_integral μ _).trans $ integral_congr_ae $ (h i).fun_comp (‖·‖^2))).sqrt

end EulerLpConvergence
open EulerLpConvergence

namespace EulerLpOperatorField

variable {F : Type*}
  [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure X) [TopologicalSpace X] [BorelSpace X] [SecondCountableTopology X] (A : BoundedContinuousFunction X (CLM E F))

/-- Mathlib's Hölder map for a bounded continuous field of operators. -/
def full : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (ContinuousLinearMap.id ℝ _).holderL μ ∞ 2 2 $ A.memLp_top.toLp A

theorem full_ae u : full μ A u =ᵐ[μ] fun x ↦ A x $ u x :=
  (coeFn_holder ..).trans $ A.memLp_top.coeFn_toLp.mono fun x hx ↦ by simp_all

theorem full_add B : full μ (A+B) = full μ A+full μ B := by
  unfold full
  rw [← map_add]
  rfl

theorem full_smul (r : ℝ) (A : BoundedContinuousFunction X (CLM E F)) : full μ (r • A) = r • full μ A := by
  unfold full
  rw [← map_smul]
  rfl

def fullLin : BoundedContinuousFunction X (CLM E F) →ₗ[ℝ] Lp E 2 μ →L[ℝ] Lp F 2 μ where
  toFun := full μ
  map_add' := full_add μ
  map_smul' := full_smul μ

def fullMap : BoundedContinuousFunction X (CLM E F) →L[ℝ] Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  LinearMap.mkContinuous (fullLin μ) 1 fun A ↦ (opNorm_le_bound (full μ A) (norm_nonneg A) fun _ ↦ norm_le_mul_norm_of_ae_le_mul $ (full_ae ..).mono fun x hx ↦ hx ▸ le_of_opNorm_le _ (A.norm_coe_le_norm x) _).trans $ by simp

end EulerLpOperatorField

-- Merged_LpDerivativeBundling
namespace EulerLpDerivative

variable {P} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ V] (μ : Measure X)
def derivativeBundling : Lp (CLM P V) 2 μ →L[ℝ] CLM P (Lp V 2 μ) :=
  ((apply ℝ V).compLpL₂ 2 μ).flip

theorem derivativeBundling_norm_le_one : ‖derivativeBundling (P := P) (V := V) μ‖ ≤ 1 :=
  le_of_eq_of_le (opNorm_flip _) $ le_trans (norm_compLpL₂_le _) $ le_of_eq_of_le (opNorm_flip _) norm_id_le

theorem derivativeBundling_ae (D : Lp (CLM P V) 2 μ) a :
    derivativeBundling μ D a =ᵐ[μ] fun x ↦ D x a :=
  coeFn_compLp ..

variable (n)
def multilinearBundling : Lp (CMLM n P V) 2 μ →L[ℝ] CMLM n P (Lp V 2 μ) :=
  (((ContinuousLinearMap.id ℝ _).compLpL₂ 2 μ).compContinuousMultilinearMap (ContinuousLinearMap.id ℝ _).flipMultilinear).flipLinear

/-- A pointwise derivative and a square-integrable increment bound give a genuine L² Fréchet derivative. -/
theorem hasFDerivAt_of_dominated {U : P → Lp V 2 μ} (F : P → X → V)
    (hU : ∀ a, U a =ᵐ[μ] F a) D
    (hpoint : ∀ᵐ x ∂μ, HasFDerivAt (F · x) (D x) 0)
    M (hM : MemLp M 2 μ) (hM0 : ∀ᵐ x ∂μ, 0 ≤ M x)
    (hbound : ∀ᶠ a in 𝓝 (0 : P), ∀ᵐ x ∂μ, ‖F a x-F 0 x‖ ≤ M x*norm a) :
    HasFDerivAt U (derivativeBundling μ D) 0 := by
  simpa [hasFDerivAt_iff_tendsto, norm_smul] using (tendsto_of_dominated μ 0 0 (fun a ↦ (coeFn_smul ..).trans $ ((coeFn_sub ..).trans
      $ ((coeFn_sub ..).trans $ (hU a).sub $ hU 0).sub $ derivativeBundling_ae ..).const_smul ‖a‖⁻¹)
    (coeFn_zero ..) (hM.add (Lp.memLp D).norm) (hbound.mono fun a ha ↦ by
      filter_upwards [ha, hM0] with x hx hm
      simp [norm_smul]
      exact inv_mul_le_of_le_mul₀ (norm_nonneg _) (by positivity) $ by linarith [norm_sub_le_of_le hx $ (D x).le_opNorm a]) $ hpoint.mono fun x hx ↦ by simpa [tendsto_zero_iff_norm_tendsto_zero, norm_smul] using hasFDerivAt_iff_tendsto.1 hx).norm

end EulerLpDerivative

-- Merged_LpParameterIntegral
namespace EulerLpParameterIntegral

/-! Actual integration of uniformly L²-bounded parameter families.
The result is proved directly on raw jointly measurable representatives,
without assuming a pre-existing Bochner path in the L² space. -/

open Set Real

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

theorem integral_norm_sq_eq (μ : Measure α) {f : α → E} (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖^2 ∂μ) = (eLpNorm f 2 μ).toReal^2 := by
  rw [toReal_eLpNorm hf.1, lpNorm_two_sq μ hf.1]

variable [NormedSpace ℝ E]

theorem intervalIntegral_memLp_and_bound
    T (hT : 0 ≤ T) μ [SFinite μ]
    (f : ℝ × β → E)
    (hf : AEStronglyMeasurable f $ (volume.restrict $ Icc 0 T).prod μ)
    C (hC : 0 ≤ C)
    (hbound : ∀ᵐ s ∂volume.restrict (Icc 0 T), MemLp (fun x ↦ f (s,x)) 2 μ ∧
      (eLpNorm (fun x ↦ f (s,x)) 2 μ).toReal ≤ C) :
    MemLp (fun x ↦ ∫ s in 0..T, f (s,x)) 2 μ ∧
      (eLpNorm (fun x ↦ ∫ s in 0..T, f (s,x)) 2 μ).toReal ≤ T*C := by
  simp [intervalIntegral.integral_of_le hT, ← integral_Icc_eq_integral_Ioc]
  set ν := volume.restrict $ Icc 0 T
  have hT' : ν.real univ = T := by aesop
  have hB := hbound.mono fun s ⟨h1, h2⟩ ↦ le_of_eq_of_le (congrArg norm $ integral_norm_sq_eq μ h1) $ le_of_eq_of_le (abs_sq _) $ pow_le_pow_left₀ toReal_nonneg h2 2
  have hprod := (integrable_prod_iff $ hf.norm.fun_pow 2).2
    ⟨hbound.mono fun s hs ↦ hs.1.integrable_norm_pow two_ne_zero, .of_bound (hf.norm.pow 2).norm.integral_prod_right' _ $ by simpa⟩
  have hg := hf.prod_swap.integral_prod_right'
  have hdom : ∀ᵐ x ∂μ, ‖∫ s, f (s,x) ∂ν‖^2 ≤ T*∫ s, ‖f (s,x)‖^2 ∂ν := by
    filter_upwards [hprod.prod_left_ae, hf.prodMk_right] with x hi hm
    have h := integral_mul_norm_le_Lp_mul_Lq .two_two (memLp_const (1:ℝ)) $ by simpa using (memLp_two_iff_integrable_sq hm.norm).2 hi
    norm_num [← sqrt_eq_rpow, hT'] at h
    grw [norm_integral_le_integral_norm, h, mul_pow, sq_sqrt hT, sq_sqrt $ by positivity]
  have hright := hprod.integral_prod_right.const_mul T
  have hg2 := hright.mono' (hg.norm.pow 2) $ by simp_all
  have hgLp := (memLp_two_iff_integrable_sq_norm hg).2 hg2
  refine ⟨hgLp, le_of_sq_le_sq (integral_norm_sq_eq μ hgLp ▸ le_trans (integral_mono_ae hg2 hright hdom) ?_) $ by positivity⟩
  rw [integral_const_mul, ← integral_integral_swap hprod]
  nlinarith [hT' ▸ le_of_abs_le (norm_integral_le_of_norm_le_const hB)]

end EulerLpParameterIntegral

-- Merged_LpFiniteTensorReconstruction
namespace EulerLpFiniteTensor

/-!
# Reconstructing actual L² tensors from finitely many coordinate fields

This qualitative finite-dimensional construction supplies literal tensor-valued
L² derivatives. Quantitative Gevrey estimates continue to use the ordered-word
norms directly, and do not pass through these coordinate norm equivalences.
-/

open ContinuousMultilinearMap
variable {W : ι → Type*}

/-- Pass a finite pointwise domination bound to L². -/
theorem finite_domination (μ : Measure X) I (f : X → V) (hf : AEStronglyMeasurable f μ)
    {H : ι → X → ℝ} (hH : ∀ i ∈ I, MemLp (H i) 2 μ)
    (hdom : ∀ x, ‖f x‖ ≤ ∑ i ∈ I, H i x) :
    MemLp f 2 μ ∧ (eLpNorm f 2 μ).toReal ≤ ∑ i ∈ I, (eLpNorm (H i) 2 μ).toReal := by
  have hs := memLp_finsetSum I hH
  rw [toReal_eLpNorm hf, sum_congr rfl fun i hi ↦ toReal_eLpNorm (hH i hi).1]
  exact ⟨hs.mono' hf $ .of_forall hdom, le_trans (lpNorm_mono_real hs hdom) $ sum_fn I H ▸ lpNorm_sum_le hH one_le_two⟩

theorem finite_weighted_domination [∀ i, NormedAddCommGroup $ W i] (μ : Measure X) I

    (f : X → V) (hf : AEStronglyMeasurable f μ) (g : ∀ i, X → W i)
    (hg : ∀ i ∈ I, MemLp (g i) 2 μ) (a : ι → ℝ) (ha : ∀ i ∈ I, 0 ≤ a i)
    (hdom : ∀ x, ‖f x‖ ≤ ∑ i ∈ I, a i * ‖g i x‖) :
    MemLp f 2 μ ∧ (eLpNorm f 2 μ).toReal ≤ ∑ i ∈ I, a i * (eLpNorm (g i) 2 μ).toReal :=
  (finite_domination μ I f hf (fun i hi ↦ (hg i hi).norm.const_smul $ a i) hdom).imp_right (le_of_le_of_eq · $ sum_congr rfl fun i hi ↦ by simp [eLpNorm_const_smul, ha i hi])

/-- A pointwise bound by a weighted sum of word norms gives the same L² bound. -/
theorem finite_norm_domination {X V W ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup V] [NormedAddCommGroup W] (μ : Measure X) I
    (f : X → V) (hf : AEStronglyMeasurable f μ) {g : ι → X → W}
    (hg : ∀ i ∈ I, MemLp (g i) 2 μ) C (hC : 0 ≤ C)
    (hdom : ∀ x, ‖f x‖ ≤ C * ∑ i ∈ I, ‖g i x‖) :
    MemLp f 2 μ ∧ (eLpNorm f 2 μ).toReal ≤ C * ∑ i ∈ I, (eLpNorm (g i) 2 μ).toReal := by
  simpa [mul_sum] using
    finite_weighted_domination μ I f hf g hg _ (fun _ _ ↦ hC)
      $ by simpa [mul_sum] using hdom

variable [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Coordinate directions in the ordinary spatial domain. -/
def direction (i : Fin 3) : Space := EuclideanSpace.single i 1

/-- A fixed bounded left inverse of the finite coordinate evaluation map. -/
def tensorReassembly n :
    CLM ((Fin n → Fin 3) → V) (CMLM n Space V) :=
  ((pi fun w ↦ apply ℝ _ V fun i ↦ direction $ w i).toLinearMap.leftInverse).toContinuousLinearMap

/-- Reconstruction is a genuine bounded map on the finite tuple of L² classes. -/
def tensorLpReassembly (μ : Measure X) n :
    CLM ((Fin n → Fin 3) → Lp V 2 μ) (Lp (CMLM n Space V) 2 μ) :=
  ∑ w, (tensorReassembly n ∘L single ℝ _ w).compLpL 2 μ ∘L proj w

/-- If the coordinate L² classes represent a literal tensor field, their
reconstruction represents that field, with no integrability assumption on it. -/
theorem tensorLpReassembly_eq_ae μ n
    {u f}
    (h : ∀ w, (u w : X → V) =ᵐ[μ] fun x ↦ f x fun i ↦ direction $ w i) :
    tensorLpReassembly μ n u =ᵐ[μ] f := by
  simp only [tensorLpReassembly, _root_.sum_apply, comp_apply, proj_apply]
  refine (coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.2 fun w ↦ (tensorReassembly n ∘L single ℝ (fun _ ↦ V) w).coeFn_compLpL $ u w, ae_all_iff.2 h] with x h2 h3
  simp only [h2, h3, sum_comp_single]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot_of_injective fun A B h ↦
    toMultilinearMap_injective $ Module.Basis.ext_multilinear
      (fun _ ↦ PiLp.basisFun 2 ℝ _) fun w ↦ by simp
                                               exact congrFun h w) _

end EulerLpFiniteTensor

end

open MeasureTheory Set Real Fin ProbabilityTheory Submodule Subtype Function
open scoped Topology ENNReal NNReal
open Classical (choice)
set_option maxHeartbeats 500000
