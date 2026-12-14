import Euler.Definitions
import Euler.CurlTransport
import PDE.Evolution.LpEvolution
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
# Piola identities for packets

Cofactor matrices, Piola pairs and constructed Piola fields, and the angular and periodic
potentials of the packet construction.
-/

open ContinuousLinearMap EulerContinuousTimeIntegral EulerLinearDuhamel EulerMeanCoefficients EulerSmoothLimit EulerVolterraConvolution Set
open scoped BoundedContinuousFunction ContDiff

variable {E U W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W]
set_option maxSynthPendingDepth 5
noncomputable section
open scoped NNReal RealInnerProductSpace Topology
open EuclideanSpace EulerAngleMeanZeroPrimitive EulerContinuousTimeWeight EulerGevrey EulerGraphPullback EulerLiftedCurl EulerLiftedGradientSpace EulerLiftedWeakDerivative EulerLinearFundamentalExistence EulerMeanBoundary EulerMetricTransport EulerParameterWordGevrey EulerTransportDerivatives EulerTransverseGramInverse Filter InnerProductSpace MeasureTheory Real WithLp

-- Merged_ClassicalBridge
namespace Euler.EulerExistenceAndSmoothnessR3

/-! Ordinary spatial smoothness, finite energy, and the pointwise time equation
follow from the independent Comparator solution class. -/

variable {u0 v p} (h : EulerExistenceAndSmoothnessR3 u0 v p)

include h

theorem velocity_time_contDiffOn x : ContDiffOn ℝ ∞ (v x ·) (Ici 0) :=
  h.velocity_smooth.comp (contDiff_prodMk_right x).contDiffOn
    fun _ ↦ mk_mem_prod trivial

theorem pointwise_euler x t (ht : 0 ≤ t) :
    HasDerivWithinAt (v x ·)
      (-fderiv ℝ (v · t) x (v x t) - gradient (p · t) x) (Ici 0) t := by
  apply ((velocity_time_contDiffOn h x).differentiableOn nofun t ht).hasDerivWithinAt.congr_deriv
  grind [h.euler x t ht]

end Euler.EulerExistenceAndSmoothnessR3

section

open Finset Metric
open EulerClassicalPressureCurl
open EulerLpSupportedSubspace EulerBoundedFieldTimeDerivative EulerContinuousPathCalculus EulerCylinderReflection EulerContinuousPathComposition EulerLpOperatorField

open EulerLpCylinderTranslation

open EulerLpCylinderPaths
open EulerCylinderFieldReflection

-- Merged_PacketPiolaPair
open EulerPacketCrossProduct

namespace EulerPacketAngularPotential
def potential (m : Space) (A : ℝ → Space) : ℝ → Space :=
  primitive period fun θ ↦ potentialMultiplier m $ A θ

end EulerPacketAngularPotential
open EulerPacketAngularPotential EulerCylinderSobolev
namespace EulerPacketPiola
open Matrix
variable (A : CLEnd Space)
def operatorMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ (A $ single j 1) i

theorem operatorMatrix_apply x :
    (A x).ofLp = operatorMatrix A *ᵥ x.ofLp := by
  ext
  nth_rw 1 [← (basisFun _ _).sum_repr x]
  simp [mulVec, dotProduct, operatorMatrix, mul_comm]

theorem adjoint_apply_coordinate q i :
    adjoint A q i = inner ℝ (A $ single i 1) q := by
  simpa [inner_single_left] using adjoint_inner_right A (single i 1) q

def coveringPotential (m : Space → Space) (A : LiftTangent → Space) (z : LiftTangent) :=
  potential (m z.1) (fun θ ↦ A (z.1, θ)) z.2

def liftedPullbackCovector (Ξ : Space → Space) (Q : LiftDomain → Space)
    (x : LiftDomain) :=
  (fderiv ℝ Ξ x.1).adjoint $ Q x

theorem liftedPullbackCovector_smooth Ξ
     Q (hX' : ContDiff ℝ ∞ Ξ)
    (hQ : LiftSmooth Q)  x :
    ContDiff ℝ ∞ (localFieldLift (liftedPullbackCovector Ξ Q) x) := ((realAdjoint (U := Space) (E := Space)).contDiff.comp
    $ (hX'.fderiv_right le_rfl).comp

      $ contDiff_const.add contDiff_fst).clm_apply $ hQ x

def liftedCurlLp (κ : ℝ) (m : Vector3) (Q : LiftDomain → Vector3)
    (hc : HasCompactSupport Q) (hQ : LiftSmooth Q) :
    LiftL2 :=
  curlTestLp κ m 0 1 (Q · 2) (hc.mono fun x hx h ↦ hx $ by simp [h]) (id fun x ↦ (hQ x).continuousLinearMap_comp $ EuclideanSpace.proj 2) +
  curlTestLp κ m 1 2 (Q · 0) (hc.mono fun x hx h ↦ hx $ by simp [h]) (id fun x ↦ (hQ x).continuousLinearMap_comp $ EuclideanSpace.proj 0) +
  curlTestLp κ m 2 0 (Q · 1) (hc.mono fun x hx h ↦ hx $ by simp [h]) (id fun x ↦ (hQ x).continuousLinearMap_comp $ EuclideanSpace.proj 1)

def piolaLiftedCurlLp (κ : ℝ) (m : Space) (Ξ : Space → Space)
    (Q : LiftDomain → Space) (hX' : ContDiff ℝ ∞ Ξ)
    (hc : HasCompactSupport Q) (hQ : LiftSmooth Q)
:=
  liftedCurlLp κ m (liftedPullbackCovector Ξ Q)
    (hc.mono fun x hx h ↦ hx $ by simp [liftedPullbackCovector, h])
    (liftedPullbackCovector_smooth Ξ Q hX' hQ)

def curlOperator :=
  (⟨⟨curlMatrix, curlMatrix_add⟩, curlMatrix_smul⟩ : LinMap (CLEnd Space) Space).toContinuousLinearMap

@[simp] theorem curlOperator_apply A : curlOperator A = curlMatrix A := rfl

variable (i)
def curlCoefficient  :=
  crossOperator.comp $ (apply ℝ Space $ single i 1).comp
    (adjoint.toContinuousLinearEquiv.toContinuousLinearMap
      : CLEnd $ CLEnd Space)

theorem curlMatrix_coordinates (D : CLM LiftTangent Space) G :
    curlMatrix (comp D $ (inl ℝ Space ℝ).comp G) =
      ∑ i, curlCoefficient i G (D $ standardDirection i.succ) := by
  have hD w : D (w, 0) = ∑ i, w i • D (standardDirection i.succ) := by simpa using congrArg (comp D $ inl ℝ Space ℝ) $ symm $ (basisFun _ _).sum_repr w
  ext k
  fin_cases k
  all_goals simp [-standardDirection_succ, curlMatrix, hD, cross, cross_apply, Fin.sum_univ_three, adjoint_apply_coordinate, inner_single_right, crossLeft_apply, curlCoefficient]
  all_goals ring

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

def curlCoefficientPath  :=
  ((curlCoefficient i).compLeftContinuousBounded Space).compLeftContinuous ℝ K

variable (G : ContinuousMap K (Space →ᵇ CLEnd Space))
theorem curlCoefficientPath_orbit (hG : ContDiff ℝ ∞ (translateCoefficientPath G)) :
    ContDiff ℝ ∞ (translateCoefficientPath $ curlCoefficientPath i G) :=
  by
  convert (curlCoefficientPath i).contDiff.comp hG
  ext
  rfl

end EulerPacketPiola
open EulerPacketPiola
namespace EulerPacketCofactor
abbrev EndSpace := CLM Space Space

def cofactorValue (A B : EndSpace) : EndSpace :=
  rankOne ℝ (single 0 1) (crossOperator (A $ single 1 1) $ B $ single 2 1)+
  rankOne ℝ (single 1 1) (crossOperator (A $ single 2 1) $ B $ single 0 1)+
  rankOne ℝ (single 2 1) (crossOperator (A $ single 0 1) $ B $ single 1 1)

def cofactorLinear : LinMap EndSpace (LinMap EndSpace EndSpace) := by
  refine .mk₂ ℝ cofactorValue ?_ ?_ ?_ ?_
  all_goals intros
  all_goals simp [cofactorValue, smul_add, -crossOperator_apply]
  all_goals abel

theorem cofactorValue_norm A B : ‖cofactorValue A B‖ ≤ 3*norm A*norm B := by
  have h i j k : ‖rankOne ℝ (single i 1 : Space) (crossOperator (A $ single j 1) $ B $ single k 1)‖ ≤ norm A*norm B := by
    simpa [crossLeft_apply] using le_trans (cross_norm_le _ _) $ by
      gcongr
      all_goals exact unit_le_opNorm _ _ $ by simp
  grw [cofactorValue, norm_add₃_le, h, h, h]
  linarith

def cofactorBilinear  :=
  cofactorLinear.mkContinuous₂ 3 cofactorValue_norm

def adjugate A  := cofactorBilinear A A

theorem adjugate_norm A : ‖adjugate A‖ ≤ 3*norm A^2 :=
  le_of_le_of_eq (cofactorValue_norm A A) $ by ring

open Matrix
theorem operatorMatrix_adjugate A :
    operatorMatrix (adjugate A) = (operatorMatrix A).adjugate := by
  ext i j
  fin_cases i, j
  all_goals simp [operatorMatrix,adjugate,cofactorBilinear,cofactorLinear,cofactorValue,
      crossLeft_apply,cross,inner_single_right,
      cross_apply,adjugate_fin_three]
  all_goals ring

section
variable (A : EndSpace) (hdet : (operatorMatrix A).det = 1)
include hdet
theorem adjugate_comp :
    (adjugate A).comp A = .id ℝ Space := by
  ext
  simp [operatorMatrix_apply, operatorMatrix_adjugate, adjugate_mul, hdet]

theorem comp_adjugate :
    comp A (adjugate A) = .id ℝ Space := by
  ext
  simp [operatorMatrix_apply, operatorMatrix_adjugate, mul_adjugate, hdet]

theorem curlMatrix_congruence B : A (curlMatrix $ A.adjoint.comp $ comp B A) = curlMatrix B := by
  refine (congrArg A ?_).trans $ DFunLike.congr_fun (comp_adjugate A hdet) _
  ext i
  fin_cases i
  all_goals simp [curlMatrix, adjoint_apply_coordinate, PiLp.inner_apply, operatorMatrix_adjugate, adjugate_fin_three, operatorMatrix_apply, mulVec, dotProduct, Fin.sum_univ_three]
  all_goals ring

end
theorem inverse_eq_adjugate {A I : EndSpace} (hdet : (operatorMatrix A).det = 1)
    (hI : ∀ v, I (A v) = v) : I = adjugate A :=
  ext fun v ↦ congr(I $ $(comp_adjugate A hdet) v).symm.trans $ hI _

end EulerPacketCofactor
open EulerPacketCofactor
def EulerPacketConstructedPiola.normal (F : Space → CLEquiv Space Space) m₀ y :=
  (F y).symm.toContinuousLinearMap.adjoint m₀

theorem EulerPacketConstructedPiola.normal_ne_zero  F m₀ (hm0 : m₀ ≠ 0)
     y : normal F m₀ y ≠ 0 := fun hz ↦ hm0 $ by
  simpa [normal, adjoint_inner_left] using congrArg (⟪·, F y m₀⟫) hz

variable (κ) (m0) (Ξ : Space → Space) (m : Space → Space) (A : LiftDomain → Space) (hX' : ContDiff ℝ ∞ Ξ) (hAc : HasCompactSupport A) (F) (hN : ContDiff ℝ ∞ (EulerPacketConstructedPiola.normal F m0)) (hm0 : m0 ≠ 0) (hm : ContDiff ℝ ∞ m) (hnz : ∀ y, m y ≠ 0) (hA : ∀ x, ContDiff ℝ ∞ (localFieldLift A x)) (hmean : ∀ y, ∫ θ in 0..period, A (y,θ) = 0)

namespace EulerPacketPeriodicPotential
def field (x : LiftDomain) :=
  AddCircle.liftIco period 0 (potential (m x.1) fun θ ↦ A (x.1,(θ : AddCircle period))) x.2

theorem field_cover (hA : Continuous A) (hmean : ∀ y, ∫ θ in 0..period, A (y,θ) = 0) z :
    field m A (coveringMap z) =
      coveringPotential m (localFieldLift A 0) z :=
  ((primitive_periodic period _ (by fun_prop) (fun θ ↦ by simp) $ ((potentialMultiplier $ m z.1).intervalIntegral_comp_comm $ Continuous.intervalIntegrable (by fun_prop) 0 period).trans $ by simp_all).sub_zsmul_eq _).trans $ by
    simp [coveringPotential, localFieldLift]
    rfl

include hm hnz hA hmean
theorem field_core x : ContDiff ℝ ∞ (localFieldLift (field m A) x) ∧ fieldFDeriv (field m A) x (0,1) = potentialMultiplier (m x.1) (A x) := by
  rcases x with ⟨y, t⟩
  induction t using QuotientAddGroup.induction_on
  rename_i θ
  have : ContDiff ℝ ∞ (coveringPotential m _) := primitive_joint_contDiff period _ $ ((((hm.norm_sq ℝ).inv $ by simpa).neg.smul $ crossOperator.contDiff.comp hm).comp contDiff_fst).clm_apply $ hA 0
  rw [fieldFDeriv, show localFieldLift (field m A) (y, θ) = (coveringPotential m _ $ (y,θ) + ·) from funext (field_cover m A (smoothField_continuous A hA) hmean $ (y,θ) + ·), fderiv_comp_add_left]
  exact ⟨this.comp $ by fun_prop, by simpa [localFieldLift] using ((this.differentiable nofun _).hasFDerivAt.comp θ $ hasFDerivAt_prodMk_right y θ).hasDerivAt.unique $ primitive_hasDerivAt period (potentialMultiplier (m y) ∘ localFieldLift A 0 ∘ Prod.mk y) (by fun_prop) θ⟩

theorem field_smooth x : ContDiff ℝ ∞ (localFieldLift (field m A) x) := (field_core m A hm hnz hA hmean x).1
end EulerPacketPeriodicPotential
namespace EulerPacketConstructedPiola
open EulerPacketPeriodicPotential
def corrector (F : Space → CLEquiv Space Space) (m0 : Space) (A : LiftDomain → Space) :=
  fun x ↦ curlMatrix ((fieldFDeriv (field (normal F m0) A) x).comp
    ((inl ℝ Space ℝ).comp (F x.1).symm.toContinuousLinearMap))

def pairLp p :=
  (open EulerMeanCoefficients in κ ^ p • piolaLiftedCurlLp κ m0 Ξ (field (normal F m0) A) hX' (.intro ((hAc.image continuous_fst).prod isCompact_univ) fun x hx ↦ by rw [field, show (fun s : ℝ ↦ A (x.1, s)) = 0 from funext fun s ↦ image_eq_zero_of_notMem_tsupport fun hs ↦ hx ⟨⟨_, hs, rfl⟩, mem_univ _⟩, show potential _ 0 = 0 by ext; simp [potential, primitive, rawPrimitive]]; rfl) (field_smooth (normal F m0) A hN (normal_ne_zero F m0 hm0) hA hmean))

theorem pairLp_ae
    (hF : ∀ y, fderiv ℝ Ξ y = F y)
    (hdet : ∀ y, (operatorMatrix $ F y).det=1)
    (htan : ∀ x, ⟪normal F m0 x.1,A x⟫=0)  p :
    pairLp κ m0 Ξ A hX' hAc F hN hm0 hA hmean p =ᵐ[liftMeasure]
      fun x ↦ (F x.1).symm $ κ^p • A x+κ^(p+1) • corrector F m0 A x :=
  (Lp.coeFn_smul ..).trans $ (((Lp.coeFn_add ..).trans $ ((Lp.coeFn_add ..).trans $ (curlTestLp_ae ..).add $ curlTestLp_ae ..).add $ curlTestLp_ae ..).const_smul _).trans $ ae_of_all _ fun x ↦ by
  have := normal_ne_zero F _ hm0
  have hc := field_core _ A hN this hA hmean x
  rw [ContinuousLinearEquiv.eq_symm_apply, Pi.smul_apply, map_smul, pow_succ, mul_smul, ← smul_add, ← show cross (normal F m0 x.1) (potentialMultiplier (normal F m0 x.1) $ A x) = A x by simp [potentialMultiplier, crossLeft_apply, cross, cross_cross_eq_smul_sub_smul', dot_eq_inner, this, htan], ← hc.2]
  congr 1
  set Q := liftedPullbackCovector Ξ $ field (normal F m0) A
  have h a k : fieldDerivative a (Q · k) x = fieldFDeriv Q x a k := fieldDerivative_linear (proj k) _ (liftedPullbackCovector_smooth Ξ _ hX' $ field_smooth _ A hN this hA hmean) a x
  erw [fieldFDeriv, ((realAdjoint.hasFDerivAt.comp 0 $ ((contDiff_infty_iff_fderiv.1 hX').2.differentiable (by simp) _).hasFDerivAt.comp 0 $ hasFDerivAt_fst.const_add _).clm_apply (hc.1.differentiable (by simp) 0).hasFDerivAt).fderiv] at h
  have (L : CLM LiftTangent Space) a b : L (κ • a, b) = κ • L (a, 0) + b • L (0, 1) := by simp [← map_smul, ← map_add]
  refine (congrArg _ ?_).trans $ (curlMatrix_congruence _ (hdet _) $ (fieldFDeriv (field (normal F m0) A) x).comp $ (liftedDirection κ m0).comp (F x.1).symm.toContinuousLinearMap).trans ?_
  all_goals ext i
  all_goals fin_cases i
  all_goals simp [curlMatrix, curlTest, h, coordinateDirection, inner_single_right, liftedDirection_apply, realAdjoint, adjoint_apply_coordinate, hF, hX'.contDiffAt.isSymmSndFDerivAt .., cross, cross_apply, this, real_inner_comm, corrector, normal, fieldFDeriv]
  all_goals ring
end EulerPacketConstructedPiola

-- Merged_ScalarEulerVorticity

/-! The ordinary vorticity equation of a Comparator solution follows from
its scalar-pressure, unforced Euler equation. -/

open EulerCompactSmoothTimeField EulerMeanCutoffCurl in
/-- Spatial curl preserves joint smoothness on a time set, including its
boundary, because spatial differentiation is always on the full space. -/
theorem Euler.ComparatorBridge.joint_vectorCurl_contDiffOn {u S}
    (hu : ContDiffOn ℝ ∞ u (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ vectorCurl (fun y ↦ u (z.1, y)) z.2)
      (S ×ˢ univ) :=
  (curlOperator.contDiff.comp_contDiffOn $ contDiffOn_spatial_fderiv hu).congr fun z hz ↦ vectorCurl_eq_matrix z.2 $ (hu.comp_contDiff (contDiff_const.prodMk contDiff_id) fun _ ↦ ⟨hz.1, trivial⟩).differentiable nofun z.2
end
