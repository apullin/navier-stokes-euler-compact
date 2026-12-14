import PDE.Evolution.BanachFlow
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Cross products, time derivatives and Lp evolutions

The Euclidean cross product as a bounded operator, normalized vector rates, strong time
derivatives through separating families of observations, flow jets, divergence of graph fields,
and Lp evolutions with supported and rectangular-cylinder data.
-/

open ContinuousLinearMap EulerContinuousTimeIntegral EulerLinearDuhamel EulerMeanCoefficients EulerSmoothLimit EulerVolterraConvolution Set
open scoped BoundedContinuousFunction ContDiff

variable {E U W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
set_option maxSynthPendingDepth 5
noncomputable section
open scoped NNReal RealInnerProductSpace Topology
open EuclideanSpace EulerAngleMeanZeroPrimitive EulerContinuousTimeWeight EulerGevrey EulerGraphPullback EulerLiftedCurl EulerLiftedGradientSpace EulerLiftedWeakDerivative EulerLinearFundamentalExistence EulerMeanBoundary EulerMetricTransport EulerParameterWordGevrey EulerTransportDerivatives EulerTransverseGramInverse Filter InnerProductSpace MeasureTheory Real WithLp

-- Merged_PacketCrossProduct
namespace EulerPacketCrossProduct

/-! The ordinary Euclidean cross product as an actual bounded linear operator. -/

open Matrix InnerProductGeometry

variable (a : Space)
def cross (b : Space) : Space := toLp 2 $ crossProduct (ofLp a) $ ofLp b

theorem cross_norm_le  b : ‖cross a b‖ ≤ norm a*norm b := by
  grw [cross, norm_ofLp_crossProduct, sin_le_one]
  simp

def crossLeft : CLEnd Space :=
  (⟨⟨cross a, by simp [cross]⟩, by simp [cross]⟩ : LinMap Space Space).mkContinuous ‖a‖ $ cross_norm_le a

theorem crossLeft_apply  b : crossLeft a b=cross a b := rfl

theorem crossLeft_norm_le : ‖crossLeft a‖ ≤ norm a :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

theorem dot_eq_inner (b : Space) : ofLp a ⬝ᵥ ofLp b=inner ℝ a b :=
  dotProduct_comm _ _

/-- Its normalization is exactly the linear map used inside the angular primitive for Q. -/
def potentialMultiplier (m : Space) : CLEnd Space :=
  (-((norm m^2)⁻¹)) • crossLeft m

-- Merged_PacketPotentialMultiplier

/-! Smoothness and actual time differentiation of the normalized cross multiplier. -/

def crossOperator : CLM Space (CLEnd Space) :=
  (show LinMap Space (CLEnd Space) from by
    refine ⟨⟨crossLeft, ?_⟩, ?_⟩
    all_goals intros; ext; simp [crossLeft_apply, cross]).mkContinuous 1
    fun a ↦ by simp [crossLeft_norm_le]

@[simp] theorem crossOperator_apply  a : crossOperator a = crossLeft a := rfl

def potentialMultiplierDerivative m mt  :=
  (2*inner ℝ m mt/(norm m^2)^2) • crossLeft m - ((norm m^2)⁻¹) • crossLeft mt

-- Merged_PacketPotentialNormalMap

def normalPotentialMap  :=
  -(crossOperator.comp $ (apply ℝ Space 1).comp $ realAdjoint (U := Space) (E := ℝ))

@[simp] theorem normalPotentialMap_apply  N :
    normalPotentialMap N = -crossLeft (adjoint N 1) := rfl

variable (m mt) (N : CLM Space ℝ) (hm : m ≠ 0) (hN : ∀ v, N v = inner ℝ m v / norm m^2)
include hN in
theorem normalVector_eq : adjoint N 1 = (norm m^2)⁻¹ • m :=
  ext_inner_right ℝ fun v ↦ by simp [adjoint_inner_left, real_inner_smul_left, hN, div_eq_inv_mul]

-- Merged_PacketNormalTimeMap

include hm hN in
theorem normalTimeMap_potential :
    normalPotentialMap ((N.comp N.adjoint).comp (toSpanSingleton ℝ mt).adjoint -
        (2 : ℝ) • (N.comp $ toSpanSingleton ℝ mt).comp N) =
      potentialMultiplierDerivative m mt := by
  simp [← crossOperator_apply, fun s ↦ show adjoint N s = s • (norm m^2)⁻¹ • m by simp [← normalVector_eq m N hN, ← map_smul], hN, inner_smul_right, adjoint_toSpanSingleton, adjoint_innerSL_apply, hm, real_inner_comm, potentialMultiplierDerivative]
  module

end EulerPacketCrossProduct

-- Merged_PacketNormalizedPrimary
namespace EulerPacketNormalizedPrimary

def unit (x : E) := ‖x‖⁻¹ • x

section
variable {x : E} (hx : x ≠ 0)
include hx
theorem unit_norm : ‖unit x‖ = 1 :=
  norm_smul_inv_norm hx

theorem unit_inner_self : ⟪unit x, unit x⟫ = 1 := by
  simp [unit_norm hx]

end
theorem unit_inner_zero {x y : E} (hxy : inner ℝ x y = 0) : ⟪unit x, unit y⟫ = 0 := by
  simp [unit, real_inner_smul_left, real_inner_smul_right, hxy]

variable [CompleteSpace E] (B : CLEnd E)
def rayRate p := -adjoint B p + ⟪p,B p⟫ • p

def velocityRate p q :=
  -B q + (2*⟪p,B q⟫) • p + ⟪q,B q⟫ • q

end EulerPacketNormalizedPrimary

-- Merged_SeparatingTimeDerivative

/-! A continuous Banach-valued path has its strong time derivative once
that derivative is continuous and is verified through a separating family
of bounded linear observations. The proof reconstructs the actual Bochner
primitive and does not infer strong convergence from pointwise convergence. -/

theorem EulerSeparatingTimeDerivative.hasDerivWithinAt {E F I} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] T (hT : 0 ≤ T) (f g : IccPath T E) (L : I → CLM E F) (hsep : Function.Injective fun u i ↦ L i u) (hd : ∀ i t (ht : t ∈ Ioo 0 T), HasDerivAt ( L i $ extendPath hT f ·) (L i $ g ⟨t,ht.1.le,ht.2.le⟩) t) t :
    HasDerivWithinAt (extendPath hT f) (g t) (EvolutionInterval T) t :=
  have H t : f t = f _ + integral T hT g t := hsep $ funext fun i ↦ by
    simp [realIntegral, ← (L i).intervalIntegral_comp_comm $ (extendPath_continuous ..).intervalIntegrable 0 t]
    simpa [extendPath] using eq_add_of_sub_eq' $ symm $ intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.2.1 ((L i).continuous.comp $ extendPath_continuous T hT f).continuousOn (fun r hr ↦ by
      have := Ioo_subset_Ioo_right t.2.2 hr
      simpa [Function.comp_def, extendPath, projIcc_of_mem hT $ Ioo_subset_Icc_self this] using hd i r this) $ ((L i).continuous.comp $ extendPath_continuous ..).intervalIntegrable 0 t
  ((integral_hasDerivWithinAt ..).const_add _).congr_of_mem (fun r _ ↦ H _) t.2

namespace SmoothTimeField
open Function BoundedContinuousFunction ContinuousMultilinearMap EulerTimeIntervalRestriction

section
universe u
variable {K E F V : Type u} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] (A : SmoothTimeField K E V) (L : CLM F E)

def precompLinear :
    SmoothTimeField K F V where
  field := (compContinuousCLM V ℝ ⟨L,L.continuous⟩).compLeftContinuous ℝ K A.field
  smooth t := (smooth A t).comp_continuousLinearMap
  jet n := ((compContinuousCLM (CMLM n F V) ℝ ⟨L,L.continuous⟩).compLeftContinuous ℝ K)
    $ mapPath (compContinuousLinearMapL (F := V) fun _ ↦ L) $ jet A n
  jet_eq n t x := (congrArg (·.compContinuousLinearMap fun _ ↦ L) $ jet_eq A n t $ L x).trans $ symm $ iteratedFDeriv_comp_right L (smooth A t) x natCastLeInftyPS

@[simp] theorem precompLinear_jet_apply n t x :
    (precompLinear A L).jet n t x = (jet A n t $ L x).compContinuousLinearMap fun _ ↦ L := rfl
end

variable {E F V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (T S) (hT : 0 ≤ T) (hS : 0 ≤ S) (hST : S ≤ T) (A A1 B : SmoothTimeField (EvolutionInterval T) E V)

variable {T} in
def realField t x := extendPath hT A.field t x

@[simp] theorem realField_apply (t : EvolutionInterval T) x :
    realField hT A t x = field A t x := by
  simp [realField, extendPath]

def TimeDerivative  := ∀ t x,
  HasDerivWithinAt (A.realField hT · x) (A1 t x) (EvolutionInterval T) t

def jointDerivative t x  :=
  (toSpanSingleton ℝ $ A1.realField hT t x).coprod
    $ A.derivative.realField hT t x

theorem realField_hasFDerivAt (htime : TimeDerivative T hT A A1) t (ht : t ∈ Ioo 0 T) x :
    HasFDerivAt (uncurry $ realField hT A) (jointDerivative T hT A A1 t x) (t,x) :=
  (hasStrictFDerivAt_uncurry_coprod
    (u := (t,x))
    (f₁ := (toSpanSingleton ℝ $ realField hT A1 · ·))
    (f₂ := realField hT A.derivative) (((isOpen_Ioo.preimage continuous_fst).eventually_mem ht).mono fun _ hp ↦ (((htime ⟨_, Ioo_subset_Icc_self hp⟩ _).hasDerivAt $ Icc_mem_nhds hp.1 hp.2).congr_deriv $ symm $ realField_apply ..).hasFDerivAt) (univ_mem' fun _ ↦ ((smooth A _).differentiable nofun _).hasFDerivAt.congr_fderiv $ symm $ derivativeField_eq A ..)
    ((toSpanSingletonLIE ℝ V).continuous.comp
      $ (extendPath_continuous ..).fst'.eval continuous_snd).continuousAt
    ((extendPath_continuous T hT A.derivative.field).fst'.eval continuous_snd).continuousAt).hasFDerivAt

def sliceFamily x :=
  superposition A $ const ℝ (EvolutionInterval T) x

variable {T S hT}

theorem TimeDerivative.map (L : CLM V W)
    {A A1 : SmoothTimeField _ E V}
    (h : TimeDerivative T hT A A1) : TimeDerivative T hT (A.map L) $ A1.map L :=
  (L.hasFDerivAt.comp_hasDerivWithinAt _ $ h · ·)

theorem TimeDerivative.precompLinear (L : CLM F E)
    {A A1 : SmoothTimeField _ E V}
    (h : TimeDerivative T hT A A1) :
    TimeDerivative T hT (A.precompLinear L) (A1.precompLinear L) := by
  intro t x
  aesop

variable {A B}
theorem TimeDerivative.restrictInitial (h : TimeDerivative T hT A B) :
    TimeDerivative S hS (compTime A $ initialInclusion hST)
      $ compTime B $ initialInclusion hST := fun t x ↦
  ((h _ x).mono $ Icc_subset_Icc_right hST).congr_of_mem (congrArg (· x) $ initial_extend hT hS hST A.field · ·) t.2

end SmoothTimeField

-- Merged_SmoothTimeFieldTimeJets
-- Merged_SmoothFlowJets
-- Merged_SmoothFlowAcceleration
-- Merged_SmoothFlowJoint
section
open ContinuousMap EulerFinitePathTensor ContinuousLinearEquiv EulerSmoothPathTimeJets
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (T : ℝ) (hT : 0 ≤ T)

/-! A literal time derivative of smooth bounded fields differentiates
every actual spatial jet, both pointwise and in the uniform field norm. -/
theorem SmoothTimeField.TimeDerivative.derivative (A A1 : SmoothTimeField (EvolutionInterval T) E V) (htime : TimeDerivative T hT A A1) :
    TimeDerivative T hT A.derivative A1.derivative := fun t x ↦ by
  have hs (B : SmoothTimeField _ E V) := B.superposition_contDiff.comp (const ℝ $ EvolutionInterval T).contDiff
  have hj B s := (jetFamily_apply T _ (hs B) 1 x s).trans $ symm $ B.jet_eq ..
  have h := jetFamily_hasDerivWithinAt T hT _ _ (hs A) (hs A1) (fun y s ↦ htime s y) 1 x t
  unfold extendPath at h
  simp [hj] at h
  exact (continuousMultilinearCurryFin1 ..).hasFDerivAt.comp_hasDerivWithinAt _ h

namespace EulerSmoothBanachFlow
variable (A : SmoothTimeField (EvolutionInterval T) E E)

variable {T} in
def velocityFamily x :=
  A.superposition $ pathFamily hT A x

theorem velocityFamily_contDiff : ContDiff ℝ ∞ (velocityFamily hT A) :=
  A.superposition_contDiff.comp $ pathFamily_contDiff ..

variable {T} in
def displacementFamily x :=
  pathFamily hT A x - (const ℝ $ EvolutionInterval T) x

theorem displacementFamily_contDiff : ContDiff ℝ ∞ (displacementFamily hT A) := (pathFamily_contDiff ..).sub $ by fun_prop

theorem displacementFamily_integral x :
    displacementFamily hT A x = integral T hT (velocityFamily hT A x) :=
  sub_eq_of_eq_add' $ pathFamily_integral ..

variable (n x)
variable {T} in
def velocityJetPath  :=
  tensorPathMap n $ iteratedFDeriv ℝ n (velocityFamily hT A) x

def displacementJetPath  :=
  tensorPathMap n $ iteratedFDeriv ℝ n (displacementFamily hT A) x

theorem velocityJetPath_apply t :
    velocityJetPath hT A n x t = iteratedFDeriv ℝ n
      (A t $ (flowData hT A).forward t ·) x :=
  tensorPath_iteratedFDeriv (velocityFamily_contDiff ..) ..

theorem displacementJetPath_integral :
    displacementJetPath T hT A n x = integral T hT (velocityJetPath hT A n x) := by
  rw [displacementJetPath, show displacementFamily hT A = _ ∘ _ from funext $ displacementFamily_integral T hT A, (integral T hT).iteratedFDeriv_comp_left
    (velocityFamily_contDiff T hT A).contDiffAt natCastLeInftyPS]
  apply tensorPath_integral

def displacement t x :=
  extendPath hT (displacementFamily hT A x) t

theorem displacement_eq (t : EvolutionInterval T) x :
    displacement T hT A t x = (flowData hT A).forward t x - x := by
  simp [displacement, extendPath]
  rfl

theorem displacement_contDiff t : ContDiff ℝ ∞ (displacement T hT A t) :=
  (displacementFamily_contDiff ..).continuousLinearMap_comp $ evalCLM ℝ _

theorem displacementJetPath_apply t :
    extendPath hT (displacementJetPath T hT A n x) t =
      iteratedFDeriv ℝ n (displacement T hT A t) x :=
  tensorPath_iteratedFDeriv (displacementFamily_contDiff ..) ..

variable (t)
theorem velocityJetPath_displacement :
    velocityJetPath hT A n x t =
      iteratedFDeriv ℝ n (fun y ↦ A t $ y + displacement T hT A t y) x := by
  simp [velocityJetPath_apply, displacement_eq]

end EulerSmoothBanachFlow
end

section

-- Merged_GraphDivergence
open Finset Metric
namespace EulerClassicalPressureCurl
open EulerNoncompactTransport
instance liftMeasure_openPos : Measure.IsOpenPosMeasure $ liftMeasure := by
  unfold liftMeasure
  infer_instance

theorem scalar_product_integrable (f g : _ → ℝ)
    (hf : LiftSmooth f)
    (hg : LiftSmooth g)
    (hgc : HasCompactSupport g) :
    Integrable (fun x ↦ f x * g x) liftMeasure :=
  ((smoothField_continuous f hf).mul $ smoothField_continuous g hg).integrable_of_hasCompactSupport hgc.mul_left

theorem spatialCutoff_eq_one {n : ℕ} {x} (hx : norm x.1 ≤ n + 1) :
    spatialCutoff n x = 1 :=
  spatialBump.one_of_mem_closedBall $ by
    rw [mem_closedBall_zero_iff, norm_smul, norm_of_nonneg (cutoffScale_pos n).le]
    exact inv_mul_le_one_of_le₀ hx $ by positivity

theorem scalar_integration_by_parts_test a (f ψ : _ → ℝ)
    (hf : LiftSmooth f)
    (hp' : ∀ x, ContDiff ℝ ∞ (localFieldLift ψ x))
    (hpc : HasCompactSupport ψ) :
    ∫ x, fieldDerivative a f x * ψ x ∂liftMeasure =
      -∫ x, f x * fieldDerivative a ψ x ∂liftMeasure := by
  rcases hpc.isCompact.exists_bound_of_continuousOn continuousOn_fst with ⟨R, hR⟩
  refine (congrArg _ $ funext fun x ↦ ?_).trans $ (scalar_integration_by_parts a (spatialCutoff ⌈R⌉₊ * f) ψ
    (spatialCutoff_compact _).mul_right hpc ( (spatialCutoff_smooth ..).mul $ hf ·) hp').trans $ congrArg _ $ congrArg _ $ funext fun x ↦ ?_
  all_goals by_cases hx : x ∈ tsupport ψ
  all_goals try simp [image_eq_zero_of_notMem_tsupport hx, fieldDerivative, ← fieldFDeriv.eq_1, fieldFDeriv_zero_outside ψ x hx]
  · refine congr($(EventuallyEq.fderiv_eq ?_) a * ψ x)
    filter_upwards [ball_mem_nhds _ one_pos] with v hv
    simp [localFieldLift, spatialCutoff_eq_one, norm_add_le_of_le (le_trans (hR x hx) $ Nat.le_ceil R) $ le_trans (norm_fst_le v) (mem_ball_zero_iff.1 hv).le]
  simp [spatialCutoff_eq_one $ by linarith [hR x hx, Nat.le_ceil R]]

theorem weak_zero {ι g} [Fintype ι] (a : ι → LiftTangent) (L : ι → CLM Vector3 ℝ)
    (hg : LiftSmooth g)
    (hw : ∀ ψ, HasCompactSupport ψ → (∀ x, ContDiff ℝ ∞ (localFieldLift ψ x)) →
      ∫ y, ∑ i, L i (g y) * fieldDerivative (a i) ψ y ∂liftMeasure = 0) x :
    ∑ i, L i (fieldDerivative (a i) g x) = 0 := by
  let q y := ∑ i, L i (fieldDerivative (a i) g y)
  have hL i : LiftSmooth (L i $ g ·) := ((L i).contDiff.comp $ hg ·)
  have hq : LiftSmooth q := (.sum fun i _ ↦ (L i).contDiff.comp $ fieldDerivative_smooth _ g hg ·)
  let c := spatialCutoff ⌈norm x.1⌉₊
  have hpsi : HasCompactSupport (c * q) := (spatialCutoff_compact ..).mul_right
  have hs : LiftSmooth (c * q) := ((spatialCutoff_smooth ..).mul $ hq ·)
  by_contra hne
  refine (((smoothField_continuous q hq).mul $ smoothField_continuous _ hs).integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := liftMeasure) (x := x) hpsi.mul_left (fun y ↦ le_of_le_of_eq (mul_nonneg spatialBump.nonneg $ mul_self_nonneg _) $ mul_left_comm ..) ?_).ne' ?_
  · simpa [c, spatialCutoff_eq_one $ le_add_of_le_of_nonneg (Nat.le_ceil _) zero_le_one] using hne
  rw [← neg_zero, ← hw _ hpsi hs, integral_finsetSum _ fun i _ ↦ scalar_product_integrable _ _ (hL i) (fieldDerivative_smooth _ _ hs) $ fieldDerivative_compact _ _ hpsi, ← sum_neg_distrib]
  simp_rw [← scalar_integration_by_parts_test _ _ _ (hL _) hs hpsi, ← integral_finsetSum _ fun i _ ↦ scalar_product_integrable _ _ (fieldDerivative_smooth _ _ $ hL i) hs hpsi]
  simp [fieldDerivative_linear _ g hg, ← sum_mul, q]

end EulerClassicalPressureCurl
open EulerClassicalPressureCurl
/-- A genuine smooth representative of a weakly lifted-divergence-free L² field has zero pointwise lifted divergence. -/
theorem EulerClassicalDivergence.divergenceFree_classical_divergence_zero κ m u (hu : u ∈ divergenceFreeSpace κ m)
    g (hrep : ⇑u =ᵐ[liftMeasure] g)
    (hg : LiftSmooth g) :
    ∀ x, ∑ i, (fieldDerivative (coordinateDirection κ m i) g x) i = 0 :=
  weak_zero _ proj hg ((integral_congr_ae $ hrep.mono fun y hy ↦ by
    simp_all [inner_eq_star_dotProduct, dotProduct, liftedGradient_component]).trans $ weak_divergence_test_integral κ m hu · ⟨·,·⟩)

namespace EulerGraphPressurePotential
def cylinderGraph (k : ℝ) (m x : Vector3) : LiftDomain :=
  (x, (k * inner ℝ m x : ℝ))

/-- A smooth representative of a lifted L² gradient has a genuine smooth scalar pressure on every physical graph. -/
theorem gradientSpace_has_graph_potential {κ} k (hk : k * κ = 1) {m p} (hp : p ∈ gradientSpace κ m)
    {g} (hrep : ⇑p =ᵐ[liftMeasure] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift g x)) :
    ∃ q : Vector3 → ℝ, ContDiff ℝ ∞ q ∧
      ∀ x, gradient q x = κ • g (cylinderGraph k m x) := by
  have := (hg 0).differentiable nofun
  have e v : graphMap k m v = k • transportDirection κ m v := by simp [graphMap_apply, transportDirection, smul_smul, hk]
  simpa [localFieldLift, cylinderGraph, graphMap_apply] using smooth_gradient_potential (κ • localFieldLift g 0 $ graphMap k m ·) (by fun_prop) fun x a b ↦ by
      simp (disch := fun_prop) [fderiv_fun_const_smul, fderiv_fun_comp]
      simp [e, ← coordinateDirections_sum, inner_eq_star_dotProduct, dotProduct, mul_sum]
      rw [sum_comm]
      congr! 2 with j - i -
      have := weak_zero ![coordinateDirection κ m j, coordinateDirection κ m i] ![EuclideanSpace.proj i, -EuclideanSpace.proj j] hg (fun ψ hpc hp' ↦ (integral_congr_ae $ by
        filter_upwards [hrep, curlTestLp_ae κ m i j ψ hpc hp']
        simp_all [curlTest, inner_add_right, inner_smul_right, inner_single_right, mul_comm, sub_eq_add_neg]).trans $ gradient_curl_pairing κ m i j ψ hpc hp' hp) $ coveringMap $ graphMap k m x
      simp_all [fieldDerivative, fderiv_localFieldLift_cover, ← coordinateDirections_sum]
      grind

end EulerGraphPressurePotential

namespace EulerCanonicalGraphPotential
variable (V) (hV : Continuous V) (q : Vector3 → ℝ) (hq : ContDiff ℝ ∞ q) (hgrad : ∀ x, gradient q x = V x)
def radialPotential x :=
  ∫ s in 0..1, ⟪V (s • x), x⟫

include hV hq hgrad
theorem radialPotential_eq_sub : radialPotential V = (q · - q 0) := by
  ext x
  simpa [radialPotential] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ show HasDerivAt (q $ · • x) ⟪V (s • x), x⟫ s by simpa [Function.comp_def, ← inner_gradient_left, hgrad] using (hq.differentiable nofun $ s • x).hasFDerivAt.comp_hasDerivAt s $ (hasDerivAt_id s).smul_const x) $ Continuous.intervalIntegrable (by fun_prop) 0 1

theorem radialPotential_smooth :
    ContDiff ℝ ∞ (radialPotential V) :=
  radialPotential_eq_sub V hV q hq hgrad ▸ hq.sub contDiff_const

theorem radialPotential_gradient x : gradient (radialPotential V) x = V x := by
  rw [radialPotential_eq_sub V hV q hq hgrad, gradient, fderiv_sub_const]
  apply hgrad
end EulerCanonicalGraphPotential

-- Merged_LpSupportedEvolution
namespace EulerBoundedFieldTimeDerivative
variable {X : Type*} [TopologicalSpace X] [CompleteSpace W] (T) (hT : 0 ≤ T) (A A' : IccPath T (BoundedContinuousFunction X W)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : CLM (BoundedContinuousFunction X W) F) (hpoint : IccPath.HasPointwiseDerivative hT A A')
include hpoint
theorem hasDerivWithinAt t (ht : t ∈ EvolutionInterval T) :
    HasDerivWithinAt (extendPath hT A) (extendPath hT A' t) (EvolutionInterval T) t :=
  (EulerSeparatingTimeDerivative.hasDerivWithinAt T hT A A' (BoundedContinuousFunction.evalCLM ℝ) DFunLike.coe_injective (fun x s hs ↦ ((hpoint s (Ioo_subset_Icc_self hs) x).hasDerivAt $ Icc_mem_nhds hs.1 hs.2).congr_deriv $ congrArg (A' · x) $ projIcc_of_mem hT _) ⟨t, ht⟩).congr_deriv $ symm $ IccExtend_of_mem hT _ ht

theorem map_hasDerivWithinAt t :
    HasDerivWithinAt (L $ extendPath hT A ·) (L $ A' t) (EvolutionInterval T) t := by
  simpa [extendPath, Function.comp_def] using L.hasFDerivAt.comp_hasDerivWithinAt _ $ hasDerivWithinAt T hT A A' hpoint t t.2

end EulerBoundedFieldTimeDerivative

section
variable {α V : Type*}
namespace EulerLpSupportedSubspace
variable [MeasurableSpace α] (μ : Measure α) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Set α) (hS : MeasurableSet S)
open EulerLiftedPressure

def cutoffOperator : CLEnd (Lp V 2 μ) :=
  coefficientOperator (A := indicator S 1) (aestronglyMeasurable_const.indicator hS) fun _ ↦ le_trans (norm_indicator_le_norm_self _ _) norm_id_le

variable {μ S} in
theorem cutoff_ae (u : Lp V 2 μ) : cutoffOperator μ S hS u =ᵐ[μ] S.indicator u :=
  (coefficientOperator_ae ..).mono fun x hx ↦ hx.trans $ by
    by_cases x ∈ S
    all_goals simp_all
def supportedSpace : Submodule ℝ $ Lp V 2 μ :=
  (ContinuousLinearMap.id ℝ _ - cutoffOperator μ S hS).ker

variable (u : Lp V 2 μ)
theorem mem_supportedSpace_iff :
    u ∈ supportedSpace μ S hS ↔ u = cutoffOperator μ S hS u := sub_eq_zero

theorem mem_supportedSpace_ae :
    u ∈ supportedSpace μ S hS ↔ ∀ᵐ x ∂μ, x ∉ S → u x = 0 := by
  rw [mem_supportedSpace_iff, Lp.ext_iff, (cutoff_ae hS u).congr_right]
  simp [EventuallyEq, eq_comm]

instance [CompleteSpace V] : CompleteSpace $ supportedSpace (V := V) μ S hS :=
  (isClosed_ker _).completeSpace_coe

def projection : Lp V 2 μ →L[ℝ] supportedSpace (V := V) μ S hS :=
  (cutoffOperator μ S hS).codRestrict _ fun u ↦ (mem_supportedSpace_ae ..).2 $ (cutoff_ae hS u).mono fun _ hx hs ↦ hx.trans $ indicator_of_notMem hs _

theorem projection_norm : ‖projection (V := V) μ S hS‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one $ le_of_opNorm_le _ (coefficientOperator_norm_le .. : ‖cutoffOperator (V := V) μ S hS‖ ≤ 1)

variable {μ S hS}
theorem projection_supported (u : supportedSpace (V := V) μ S hS) :
    projection μ S hS u = u :=
  Subtype.ext $ symm $ sub_eq_zero.1 u.2
end EulerLpSupportedSubspace

theorem EulerLpSupportedConstructedEvolution.fundamental_pointwise_derivative [TopologicalSpace α] [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (T : ℝ) (hT : 0 ≤ T) (B : C(Icc 0 T,α →ᵇ CLEnd V)) t (ht : t ∈ EvolutionInterval T) x :
    HasDerivWithinAt
      (extendPath (Y := α →ᵇ CLEnd V) hT (fundamentalPath hT B).forward · x)
      (comp (extendPath (Y := α →ᵇ CLEnd V) hT B t x)
        $ extendPath (Y := α →ᵇ CLEnd V) hT (fundamentalPath hT B).forward t x)
      (Icc 0 T) t := by
  simp [extendPath, projIcc_of_mem hT ht]
  exact (BoundedContinuousFunction.evalCLM ℝ x).hasFDerivAt.comp_hasDerivWithinAt t $ (fundamentalPath hT B).derivative ⟨t,ht⟩

namespace EulerLpOperatorField
open EulerLpSupportedSubspace
variable [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [SecondCountableTopology α] (μ : Measure α) [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Set α) (hS : MeasurableSet S) (A : α →ᵇ CLM E F)

theorem full_mem (u : supportedSpace (V := E) μ S hS) :
    full μ A u ∈ supportedSpace μ S hS := by
  rw [mem_supportedSpace_ae]
  filter_upwards [full_ae μ A u, (mem_supportedSpace_ae ..).1 u.2]
  simp_all

def supported : supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS :=
  ((full μ A).comp (supportedSpace μ S hS).subtypeL).codRestrict _ $ full_mem μ S hS A

theorem supported_norm_le {C} (hC : 0 ≤ C)
    (hbound : ∀ x ∈ S, ‖A x‖ ≤ C) : ‖supported μ S hS A‖ ≤ C :=
  opNorm_le_bound _ hC fun u ↦ by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [full_ae μ A u, (mem_supportedSpace_ae ..).1 u.2] with x ha
    erw [ha]
    by_cases x ∈ S
    all_goals simp_all [le_of_opNorm_le]
def supportedMap : CLM (α →ᵇ CLM E F) (supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) :=
  LinearMap.mkContinuous
    ({ toFun := supported μ S hS
       map_add' A B := ext fun u ↦ Subtype.ext $ congrArg (· u) (full_add μ A B)
       map_smul' r A := ext fun u ↦ Subtype.ext $ congrArg (· u) (full_smul μ r A) } :
      _ →ₗ[ℝ] _) 1 fun A ↦ by
    simpa using supported_norm_le μ S hS A (norm_nonneg A) fun x _ ↦ A.norm_coe_le_norm x

theorem supported_mul (A B : α →ᵇ CLEnd V) :
    supported μ S hS (A*B) = comp (supported μ S hS A) (supported μ S hS B) := by
  ext u : 3
  filter_upwards [full_ae μ (A*B) u, full_ae μ A $ full μ B u, full_ae μ B u] with x hab ha hb
  erw [hab, ha, hb]
  rfl

end EulerLpOperatorField
end

open EulerLpSupportedSubspace EulerBoundedFieldTimeDerivative EulerContinuousPathCalculus EulerCylinderReflection EulerContinuousPathComposition EulerLpOperatorField

namespace EulerLpCylinderTranslation
abbrev CylinderL2 (V : Type*) [NormedAddCommGroup V] := Lp V 2 liftMeasure

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def translate (a : LiftTangent) : LIsom (CylinderL2 V) (CylinderL2 V) :=
  Lp.compMeasurePreservingₗᵢ ℝ (·+coveringMap a)
    $ measurePreserving_translation $ coveringMap a

theorem translate_ae a (u : CylinderL2 V) :
    translate a u =ᵐ[liftMeasure] fun x ↦ u $ x+coveringMap a :=
  Lp.coeFn_compMeasurePreserving u $ measurePreserving_translation $ coveringMap a

@[simp] theorem translate_zero (u : CylinderL2 V) : translate 0 u = u := by
  simp [translate, coveringMap, Prod.mk_zero_zero]
  apply Lp.compMeasurePreserving_id_apply

theorem translate_add a b (u : CylinderL2 V) :
    translate a (translate b u) = translate (a+b) u :=
  (Lp.compMeasurePreserving_comp_apply ..).symm.trans $ by aesop

/-- This is an actual strongly continuous action on the full cylinder L². -/
theorem translate_continuous (u : CylinderL2 V) :
    Continuous (translate · u) :=
  continuous_const.compMeasurePreservingLp (ContinuousMap.continuous_of_continuous_uncurry (.addRight $ coveringMap ·) $ continuous_snd.add (coveringMap_isOpenQuotient).continuous.fst') (measurePreserving_translation $ coveringMap ·) $ by norm_num

theorem _root_.EulerLpCylinderCoefficients.clm_fst_jet_bound {X Y} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Space → X} (hf : ContDiff ℝ ∞ f) (L : CLM X Y) (hL : norm L ≤ 1)
    {n} {C} (hb : ∀ a, ‖iteratedFDeriv ℝ n f a‖ ≤ C) {a} :
    ‖iteratedFDeriv ℝ n (fun b : LiftTangent ↦ L $ f b.1) a‖ ≤ C := by
  erw [(fst ..).iteratedFDeriv_comp_right (L.contDiff.comp hf) a natCastLeInftyPS]
  grw [ContinuousMultilinearMap.norm_compContinuousLinearMap_le, norm_iteratedFDeriv_comp_left L hf.contDiffAt natCastLeInftyPS, hL, hb]
  simp

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def pathTranslate (a : LiftTangent) : CLEnd C(K,CylinderL2 V) :=
  (translate a).toContinuousLinearMap.compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem pathTranslate_apply a (u : ContinuousMap K $ CylinderL2 V) t :
    pathTranslate a u t = translate a (u t) := rfl
end

section
variable {V K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace K]
@[simp] theorem pathTranslate_zero (f : ContinuousMap K $ CylinderL2 V) : pathTranslate 0 f = f := by measurability

theorem pathTranslate_add a b (f : ContinuousMap K $ CylinderL2 V) :
    pathTranslate a (pathTranslate b f) = pathTranslate (a+b) f :=
  by ext1; apply translate_add
end

section

def fieldLift : CLM (BoundedContinuousFunction Space W) (BoundedContinuousFunction LiftDomain W) :=
  BoundedContinuousFunction.compContinuousCLM W ℝ ⟨Prod.fst,continuous_fst⟩

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def fieldPathLift :=
  (fieldLift (W := W)).compLeftContinuous ℝ K
end

def spatialSet (S : Set Space) : Set $ LiftDomain := Prod.fst ⁻¹' S

theorem spatialSet_measurable {S : Set Space} (hS : MeasurableSet S) :
    MeasurableSet $ spatialSet S := hS.preimage measurable_fst

theorem translate_mem {V} [NormedAddCommGroup V] [InnerProductSpace ℝ V] a S Ω (hS : MeasurableSet S) (hO : MeasurableSet Ω) (hsub : {x | x + a.1 ∈ S} ⊆ Ω) (u : supportedSpace (V := V) liftMeasure (spatialSet S) $ spatialSet_measurable hS) :
    translate a (u : CylinderL2 V) ∈
      supportedSpace liftMeasure (spatialSet Ω) (spatialSet_measurable hO) := by
  rw [mem_supportedSpace_ae]
  filter_upwards [translate_ae a u.1, (measurePreserving_translation $ coveringMap a).quasiMeasurePreserving.ae $ (mem_supportedSpace_ae ..).1 u.2] with x hx hout hnot
  exact hx.trans $ hout fun hs ↦ hnot $ hsub hs
end EulerLpCylinderTranslation
open EulerLpCylinderTranslation

namespace EulerLpCylinderPaths
abbrev Supported V [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {S : Set Space} (hS : MeasurableSet S) :=
  supportedSpace (V := V) liftMeasure (spatialSet S) $ spatialSet_measurable hS

variable {K V : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup V] [InnerProductSpace ℝ V] {S : Set Space} (hS : MeasurableSet S)

variable {hS} in
def includePath : CLM C(K,Supported V hS) C(K,CylinderL2 V) :=
  (Supported V hS).subtypeL.compLeftContinuous ℝ K

def projectPath : CLM C(K,CylinderL2 V) C(K,Supported V hS) :=
  (projection liftMeasure (spatialSet S) _).compLeftContinuous ℝ K

theorem includePath_norm : ‖includePath (K := K) (V := V) (hS := hS)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  aesop

theorem projectPath_norm : ‖projectPath (K := K) (V := V) hS‖ ≤ 1 :=
  le_trans postcomposition_norm $ projection_norm ..

omit [CompactSpace K] in
theorem project_include (f : ContinuousMap K $ Supported V hS) :
    projectPath hS (includePath f) = f :=
  by ext1; apply projection_supported

end EulerLpCylinderPaths
open EulerLpCylinderPaths
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace EulerCylinderFieldReflection

def reflection : LIsom (CylinderL2 V) (CylinderL2 V) :=
  Lp.compMeasurePreservingₗᵢ ℝ (-·) measurePreserving_reflection

variable (u : CylinderL2 V)
theorem reflection_ae :
    reflection u =ᵐ[liftMeasure] fun x ↦ u $ -x :=
  Lp.coeFn_compMeasurePreserving ..

theorem reflection_of_representative f (hf : u =ᵐ[liftMeasure] f) (c : ℝ) (hc : ∀ x, f (-x) = c • f x) :
    reflection u = c • u := by
  apply Lp.ext
  filter_upwards [reflection_ae u,
    measurePreserving_reflection.quasiMeasurePreserving.ae hf,
    Lp.coeFn_smul c u, hf] with x hr hn hs he
  simp [*]

end EulerCylinderFieldReflection
variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem EulerLpCylinderTranslation.path_block_constant {ι : Type*} [Fintype ι] (directions : ι → LiftTangent) q
    (f : ContinuousMap K $ CylinderL2 V) (hf : ContDiff ℝ ∞ (pathTranslate · f)) n a :
    block directions q (pathTranslate · f) n a =
      block directions q (pathTranslate · f) n 0 := by
  have H m : iteratedFDeriv ℝ m (pathTranslate · f) a = (pathTranslate a).compContinuousMultilinearMap (iteratedFDeriv ℝ m (pathTranslate · f) 0) := by
    simp [← (pathTranslate a).iteratedFDeriv_comp_left hf.contDiffAt natCastLeInftyPS, Function.comp_def, pathTranslate_add, iteratedFDeriv_comp_add_left (f := (pathTranslate · f))]
  simp [block_eq_sum_levels, hf, wordSum, wordDerivative, H, ContinuousMap.norm_eq_iSup_norm]
end
open EulerCylinderFieldReflection

-- Merged_LpCylinderRectangular
namespace EulerLpCylinderRectangular
section
variable {F K ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [TopologicalSpace K] [CompactSpace K] [Fintype ι]

def fullOperatorMap : CLM (Space →ᵇ CLM E F) (CylinderL2 E →L[ℝ] CylinderL2 F) :=
  (fullMap (E := E) (F := F) liftMeasure).comp fieldLift

variable (A : Space →ᵇ CLM E F)
@[simp] theorem fullOperatorMap_apply :
    fullOperatorMap A = full liftMeasure (fieldLift A) := rfl

theorem fullOperatorMap_ae u :
    fullOperatorMap A u =ᵐ[liftMeasure] fun x ↦ A x.1 (u x) :=
  full_ae ..

theorem fullOperatorMap_add_ae {G} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (A : Space →ᵇ CLM E F) (B : Space →ᵇ CLM G F) u v :
    (fullOperatorMap A u + fullOperatorMap B v : CylinderL2 F) =ᵐ[liftMeasure]
      fun x ↦ A x.1 (u x) + B x.1 (v x) :=
  (Lp.coeFn_add _ _).trans $ (fullOperatorMap_ae ..).add $ fullOperatorMap_ae ..

def fullPathMap  :=
  (fullOperatorMap (E := E) (F := F)).compLeftContinuous ℝ K

theorem fullPathMap_norm : ‖fullPathMap (K := K) (E := E) (F := F)‖ ≤ 1 :=
  le_trans postcomposition_norm $ le_trans (opNorm_comp_le _ _) $ mul_le_one₀ (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _) $ BoundedContinuousFunction.norm_compContinuousCLM_le_one _

def fullMultiplierMap  :=
  (coefficientMap (K := K)
    (E := CylinderL2 E) (F := CylinderL2 F)).comp fullPathMap

theorem fullOperator_translation (a : LiftTangent) (A : Space →ᵇ CLM E F) u :
    fullOperatorMap (translated A a.1) (translate a u) =
      translate a (fullOperatorMap A u) := by
  apply Lp.ext
  filter_upwards [fullOperatorMap_ae (translated A a.1) $ translate a u,
    translate_ae a u,
    translate_ae a $ fullOperatorMap A u,
    (measurePreserving_translation $ coveringMap a).quasiMeasurePreserving.ae
      $ fullOperatorMap_ae A u]
    with x hl hu hr hA
  simp_all [translated, coveringMap]

variable (S : Set Space) (hS : MeasurableSet S)

def supportedOperatorMap : CLM (Space →ᵇ CLM E F) (Supported E hS →L[ℝ] Supported F hS) :=
  (supportedMap (E := E) (F := F)
    liftMeasure (spatialSet S) _).comp fieldLift

def supportedPathMap : CLM C(K,Space →ᵇ CLM E F) C(K,Supported E hS →L[ℝ] Supported F hS) :=
  (supportedOperatorMap (E := E) (F := F) S hS).compLeftContinuous ℝ K

def supportedMultiplierMap : CLM C(K,Space →ᵇ CLM E F) (CLM C(K,Supported E hS) C(K,Supported F hS)) :=
  (coefficientMap (K := K)
    (E := Supported E hS) (F := Supported F hS)).comp $ supportedPathMap S hS

section
variable (A : ContinuousMap K (Space →ᵇ CLM E F)) (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

theorem fullMultiplier_translation u a : pathTranslate a (fullMultiplierMap A u) = fullMultiplierMap (translateCoefficientPath A a.1) (pathTranslate a u) :=
  symm $ by ext1; exact fullOperator_translation a ..

include hA

theorem product_orbit_contDiff {u}
    (hu : ContDiff ℝ ∞ (pathTranslate · u)) :
    ContDiff ℝ ∞ (pathTranslate · (fullMultiplierMap A u)) := by
  simp_rw [fullMultiplier_translation]
  fun_prop

variable {A} in
theorem product_orbit_block_bound {directions : ι → LiftTangent} (hd : ∀ i, ‖directions i‖ ≤ 1) {q u}
    (hu : ContDiff ℝ ∞ (pathTranslate · u))
    {Rc C R D} (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbA : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) a‖ ≤ C*majorant Rc 0 n)
    {d} (hbu : ∀ n, block directions q (pathTranslate · u) n 0 ≤
      D*majorant R d n) n :
    block directions q (pathTranslate · (fullMultiplierMap A u)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*D)*majorant R d n := by
  simp_rw [fullMultiplier_translation]
  have := fullMultiplierMap.contDiff.comp $ hA.comp $ contDiff_fst (F := ℝ)
  exact block_clm_apply_gevrey_at directions q _ _ this hu 0 _ _ _ _
    (sobolevCoefficientRadius_nonneg Rc hRc) hR (sobolevCoefficientAmplitude_nonneg q Rc C hRc hC) hD
    (coefficientBlock_of_tensor_bound hd this hRc hC
      (fun k _ ↦ EulerLpCylinderCoefficients.clm_fst_jet_bound hA fullMultiplierMap (by grw [fullMultiplierMap, opNorm_comp_le, coefficientMap_norm, fullPathMap_norm, one_mul]) $ hbA k) · 0)
    d hbu n

variable {A} in
theorem supported_product_orbit_contDiff {S} {hS}
    {u}
    (hu : ContDiff ℝ ∞ (pathTranslate · (includePath u))) :
    ContDiff ℝ ∞ (pathTranslate · (includePath
      $ supportedMultiplierMap S hS A u)) :=
  product_orbit_contDiff A hA hu
end

theorem _root_.EulerCylinderFieldReflection.reflection_fullOperator
    (hA : ∀ x, A (-x) = A x) u :
    reflection (fullOperatorMap A u) = fullOperatorMap A (reflection u) := by
  apply Lp.ext
  filter_upwards [reflection_ae $ fullOperatorMap A u, measurePreserving_reflection.quasiMeasurePreserving.ae $ fullOperatorMap_ae A u, fullOperatorMap_ae A $ reflection u, reflection_ae u] with x hr hn hf hu
  simp_all
variable [CompleteSpace F] (T : ℝ) (hT : 0 ≤ T) (A A1 : C(Icc 0 T,Space →ᵇ CLM E F))

  (hA : IccPath.HasPointwiseDerivative hT A A1)

include hA

theorem fullPath_hasDerivWithinAt t :
    HasDerivWithinAt (extendPath hT $ fullPathMap A)
      (fullPathMap A1 t) (EvolutionInterval T) t :=
  map_hasDerivWithinAt T hT A A1 fullOperatorMap hA t

theorem fullProduct_hasDerivWithinAt
    (u u1 : IccPath T $ CylinderL2 E)
    (hu : IccPath.HasDerivative hT u u1)
    t :
    HasDerivWithinAt (extendPath hT $ fullMultiplierMap A u)
      (fullMultiplierMap A1 u t + fullMultiplierMap A u1 t)
      (EvolutionInterval T) t :=
  ((fullPath_hasDerivWithinAt T hT A A1 hA t).clm_apply $ hu t).congr_deriv $ by
    simp [extendPath]
    rfl
end

variable {K F : Type*} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : Set Space) (hS : MeasurableSet S) (g : ContinuousMap K ℝ)

def normalResidualPath (N : ContinuousMap K $ Space →ᵇ CLM E ℝ) (M : ContinuousMap K $ Space →ᵇ CLEnd E) f v :=
  fullMultiplierMap N $ f - (2 : ℝ) • fullMultiplierMap M v

theorem supportedMultiplier_weight (A : ContinuousMap K $ Space →ᵇ CLM E F)
    (u : ContinuousMap K $ Supported E hS) :
    supportedMultiplierMap S hS A (weight g u) =
      weight g (supportedMultiplierMap S hS A u) := by ext1 t; exact (supportedPathMap S hS A t).map_smul ..

theorem include_weight (u : ContinuousMap K $ Supported E hS) :
    includePath (weight g u) = weight g (includePath u) := rfl

theorem translate_weight a (u : ContinuousMap K $ CylinderL2 E) :
    pathTranslate a (weight g u) = weight g (pathTranslate a u) := by measurability

end EulerLpCylinderRectangular

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (S : Set Space) (hS : MeasurableSet S) (T) (hT : 0 ≤ T) (Ω : Set Space) (hO : MeasurableSet Ω) (B : IccPath T (Space →ᵇ CLEnd V)) (hB : ContDiff ℝ ∞ (translateCoefficientPath B))
open EulerLpCylinderRectangular
namespace EulerLpCylinderCoefficients
open EulerLpSupportedConstructedEvolution

def liftedOperatorPath (A : IccPath T $ Space →ᵇ CLEnd V) :
    IccPath T (CLEnd $ Supported V hS) :=
  ⟨fun t ↦ supported liftMeasure (spatialSet S) _ $ fieldPathLift A t, (supportedMap ..).continuous.comp (fieldPathLift A).continuous⟩

def liftedOperatorPathMap : IccPath T (Space →ᵇ CLEnd V) →L[ℝ]
    IccPath T (CLEnd $ Supported V hS) :=
  LinearMap.mkContinuous
    { toFun := liftedOperatorPath S hS T
      map_add' := id $ map_add $ supportedPathMap S hS
      map_smul' := id $ map_smul $ supportedPathMap S hS } 1 fun A ↦
    (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ le_trans (supported_norm_le _ _ _ (fieldLift $ A t) (norm_nonneg _) fun x _ ↦ (A t).norm_coe_le_norm x.1) $ by simpa using A.norm_coe_le_norm t

def constructedEvolution : Evolution T hT $ liftedOperatorPath S hS T B where
  forward := liftedOperatorPath S hS T (fundamentalPath hT B).forward
  backward := liftedOperatorPath S hS T (fundamentalPath hT B).backward
  forward_backward t := by
    erw [← supported_mul]
    ext u : 3
    exact (full_ae ..).mono fun x ha ↦ ha.trans congr($((fundamentalPath hT B).forward_backward t) x.1 _)
  backward_forward t := by
    erw [← supported_mul]
    ext u : 3
    exact (full_ae ..).mono fun x ha ↦ ha.trans congr($((fundamentalPath hT B).backward_forward t) x.1 _)
  derivative t := by
    erw [← supported_mul]
    exact map_hasDerivWithinAt T hT _ (fieldPathLift B * fieldPathLift (fundamentalPath hT B).forward) (supportedMap ..) ( fundamental_pointwise_derivative T hT B · · ·.1) t

include hB in
omit [CompleteSpace V] in
theorem mixedCoefficient_contDiff :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ liftedOperatorPath S hS T $ translateCoefficientPath B a.1) :=
  (liftedOperatorPathMap ..).contDiff.comp $ hB.comp contDiff_fst

end EulerLpCylinderCoefficients
open EulerLpCylinderCoefficients

namespace EulerLpCylinderRegularForward

variable (K) (hK : MeasurableSet K) (hKc : IsCompact K) (hOo : IsOpen Ω) (hsub : K ⊆ Ω) (g : IccPath T ℝ) (hg : ∀ t, 0 < g t) (f : IccPath T (CylinderL2 V)) (a0 : CylinderL2 V)
def solutionFamily (a : LiftTangent) :
    IccPath T (Supported V hO) :=
  (constructedEvolution Ω hO T hT $ translateCoefficientPath B a.1).weightedSolution g hg
    (projectPath hO $ pathTranslate a f) $
    projection _ _ (spatialSet_measurable hO) $ translate a a0

include hB in
theorem solutionFamily_contDiff (hf : ContDiff ℝ ∞ (pathTranslate · f))
    (ha0 : ContDiff ℝ ∞ (translate · a0)) :
    ContDiff ℝ ∞ (solutionFamily T hT Ω hO B g hg f a0) :=
  weightedSolution_contDiff T hT _ g hg _
    (mixedCoefficient_contDiff Ω hO T B hB)
    ((projectPath (K := EvolutionInterval T) (V := V) hO).contDiff.comp hf) $ (projection (V := V) liftMeasure _ $ spatialSet_measurable hO).contDiff.comp ha0

include hKc hOo hsub in
theorem solutionFamily_translation_eventually (f : IccPath T $ Supported V hK) (a0 : Supported V hK) :
    (includePath
      $ solutionFamily T hT Ω hO B g hg (includePath f) a0 ·) =ᶠ[𝓝 0]
      (pathTranslate · (includePath
        $ (constructedEvolution K hK T hT B).weightedSolution g hg f a0)) := by
  rcases hKc.exists_thickening_subset_open hOo hsub with ⟨δ,hd',hinside⟩
  filter_upwards [ball_mem_nhds _ hd'] with a ha

  let L := ((translate a).toContinuousLinearMap.comp (Supported V hK).subtypeL).codRestrict _ $ translate_mem a K Ω hK hO fun x hx ↦ hinside $ mem_thickening_iff.2 ⟨_, hx, by simpa using lt_of_le_of_lt (norm_fst_le a) $ mem_ball_zero_iff.1 ha⟩
  erw [solutionFamily, project_include hO $ L.compLeftContinuous ℝ _ f, projection_supported $ L a0]
  exact congrArg _ $ show _ = L.compLeftContinuous ℝ _ _ by
    unfold Evolution.weightedSolution
    convert congrArg (normalize g hg) ((constructedEvolution K hK T hT B).solution_map _ L ?_ (weight g f) a0) using 3
    rotate_right
    exact fun t u ↦ Subtype.ext $ fullOperator_translation a _ u.1
    all_goals ext
    all_goals simp [AddMonoidHom.compLeftContinuous]
end EulerLpCylinderRegularForward
variable {S}
def EulerCylinderFieldReflection.supportedReflection (hSym : ∀ x, -x ∈ S ↔ x ∈ S) : CLEnd (Supported V hS) :=
  ((reflection).toContinuousLinearMap.comp (Supported V hS).subtypeL).codRestrict
    _ fun u ↦ (mem_supportedSpace_ae ..).2 $ by
      filter_upwards [reflection_ae (u : CylinderL2 V), (measurePreserving_reflection).quasiMeasurePreserving.ae $ (mem_supportedSpace_ae ..).1 u.2] with x hr hu hx
      exact hr.trans $ hu (hx ∘ (hSym _).1)
variable (S)
theorem EulerCylinderForwardParity.solution_reflection_neg (hSym : ∀ x, -x ∈ S ↔ x ∈ S) (T : ℝ) (hT : 0 ≤ T) (B : C(Icc 0 T,Space →ᵇ CLEnd V)) (hB : ∀ t x, B t (-x) = B t x) (U : Evolution T hT $ liftedOperatorPath S hS T B) (f : C(Icc 0 T,Supported V hS)) {a0}
    (hf : ∀ t, supportedReflection hS hSym (f t) = -f t)
    (ha0 : supportedReflection hS hSym a0 = -a0) t :
    supportedReflection hS hSym (U.solution f a0 t) = -U.solution f a0 t := by
  erw [← congr($(U.solution_map U (supportedReflection hS hSym) (fun t u ↦ Subtype.ext $ symm $ reflection_fullOperator _ (hB t) u.1) f a0) t), show (supportedReflection hS hSym).compLeftContinuous ℝ _ f = -f from ContinuousMap.ext hf, ha0]
  simp [Evolution.solution_eq_operators]
  abel
end

end
