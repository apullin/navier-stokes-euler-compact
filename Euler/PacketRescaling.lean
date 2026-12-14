import Euler.PacketTower
import Mathlib.RingTheory.DedekindDomain.SInteger -- Used by downstream `open Set hiding unit`.

/-!
# Packet rescaling and correction sources

Physical Euler transforms and rescalings of packets, child particle times, correction source
data, scalar pressure gradients, coordinate jets and residuals, profile regularity, radius cost
polynomials, forward forced bounds and the initialized packet bounds.
-/

open AddSubgroup ContinuousLinearMap EuclideanSpace EulerAllOrderCorrectionData EulerBoundedFieldCalculus EulerCoefficientPath EulerContinuousTimeIntegral EulerCorrectionEnergyData EulerCorrectionResidualCancellation EulerCylinderAnglePrimitive EulerCylinderFieldReflection EulerCylinderGraphGevrey EulerCylinderPathProduct EulerCylinderScalarPrimitive EulerCylinderSlowCurl EulerCylinderSobolev EulerCylinderSobolevSpace EulerCylinderSpatialEmbedding EulerCylinderSpatialMean EulerFiniteGrades EulerGevrey EulerGevreyComposition EulerGevreyCutoff EulerGevreyGrowthCoefficient EulerGevreyMetricEstimate EulerGevreyProductLp EulerGraphPullback EulerH6Nonlinear EulerH6Pressure EulerJetProductBounds EulerLagrangian EulerLiftedGradientSpace EulerLiftedWeakDerivative EulerLinearDuhamel EulerLpConvergence EulerLpCylinderRectangular EulerLpCylinderTranslation EulerLpTranslation EulerMeanClassicalWordBounds EulerMeanCoefficients EulerMeanScalarPressure EulerMeanSmoothRepresentative EulerMeanSolenoidal EulerMeanTranslatedGevrey EulerMeanVariationalInverse EulerMetricTransport EulerNonlinearEnergyConstants EulerOperatorGevreyCalculus EulerPacketCoarseMajorant EulerPacketCofactor EulerPacketCrossProduct EulerPacketCylinderField EulerPacketPiola EulerPacketPointJets EulerPacketProfileRecursion EulerPacketShiftArithmetic EulerPacketTailBound EulerPacketTimeProfile EulerParameterWordGevrey EulerSmoothLimit EulerSobolevCoefficientPressure EulerSobolevDerivativeNorm EulerSobolevGevreyOperators EulerSobolevPointEvaluation EulerSourceCylinderForwardSobolev EulerSourceNormalCoefficient EulerSpatialCutoffs EulerTimeIntervalRestriction EulerTimeLp EulerTimeLpGramSobolev EulerTransverseFixedSpaceInverse EulerTransverseForwardCoefficientGevrey EulerTransverseGramInverse EulerTransverseGramPath EulerTransverseNormalResidual EulerTransversePacketJoin EulerTransversePacketProvider EulerVolterraConvolution Fact InnerProductSpace MeasureTheory
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace Topology
open Set hiding unit
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
variable {E V ι U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι] [NormedAddCommGroup U] [InnerProductSpace ℝ U] {κ : ℝ}
noncomputable section
variable (ell : ℝ)
open Nat SmoothTimeField EulerCoefficientJetPressureBounds EulerFixedEvolutionSobolev Real

abbrev LiftAxis := Fin 4

-- Merged_PacketPhysicalEulerTransform
namespace EulerPacketPhysicalTransform

/-! Actual differentiation through the oscillating phase graph and a parent
flow. These identities convert the normalized lifted equation into the
ordinary Euler momentum residual of the physical perturbation. -/

def spaceTimeGraph k (m : E) :=
  prodMap (.id ℝ ℝ) $ graphMap k m

theorem spaceTimeGraph_apply k (m : E) q :
    spaceTimeGraph k m q = (q.1,q.2,k*inner ℝ m q.2) := rfl

def graphVelocity (κ : ℝ) k m (F : ℝ × E → CLEnd E)
    (z : _ → E) q :=
  κ • F q (z $ spaceTimeGraph k m q)

def inverseCoordinates (Y : ℝ × E → E) q := (q.1,Y q)

def physicalVelocity κ k (m : E) F z Y :=
  graphVelocity κ k m F z ∘ inverseCoordinates Y

def physicalPressure (Q : ℝ × E → ℝ) Y :=
  Q ∘ inverseCoordinates Y

end EulerPacketPhysicalTransform

-- Merged_EulerRescaling
namespace EulerRescaling

theorem scale_gradient {a b : ℝ} p (x : E) :
    gradient (fun y ↦ a*p (b • y)) x = (a*b) • gradient p (b • x) := by
  simp [gradient, ← smul_eq_mul, ← Pi.smul_def, fderiv_const_smul_field, fderiv_comp_smul]

theorem momentumResidual_zero {a b c} {C : CLEnd $ ℝ × E}
    (hC : ∀ q, C q=(a*q.1,b • q.2)) (hc : b*c=a)
    {u p q}
    (hu : DifferentiableAt ℝ u $ C q)
    (he : momentumResidual u p (C q)=0) :
    momentumResidual (fun z ↦ c • u (C z)) (fun z ↦ c^2*p (C z)) q=0 := by
  unfold momentumResidual at *
  erw [((hu.hasFDerivAt.comp q C.hasFDerivAt).const_smul c).fderiv, smul_apply, comp_apply, show C (1, _) = a • (1, u $ C q) by simp_all [smul_smul], map_smul]
  simp_all [scale_gradient (p ⟨a*q.1,·⟩)]
  subst hc
  linear_combination (norm := module) (b*c^2) • he

end EulerRescaling

-- Merged_PhysicalL2Scaling
namespace EulerPhysicalL2Scaling

def scale (f : Space → V) := fun x ↦ ell • f (ell⁻¹ • x)

theorem iteratedFDeriv_scale (f : Space → V) (hf : ContDiff ℝ ∞ f) n x :
    iteratedFDeriv ℝ n (scale ell f) x =
      (ell*ell⁻¹^n) • iteratedFDeriv ℝ n f (ell⁻¹ • x) := by
  have := contDiff_infty.1 hf n
  erw [iteratedFDeriv_const_smul_apply', iteratedFDeriv_comp_const_smul, smul_smul]
  all_goals fun_prop

end EulerPhysicalL2Scaling

-- Merged_ChildParticleTime
/-! The literal child map X(t,Y(t,a)), its actual velocity, and its
actual acceleration, as continuous smooth coefficient paths. -/

namespace EulerChildParticleTime

variable {K E : Type} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (P P1 P2 D D1 D2 : SmoothTimeField K E E)

@[simps! field_apply_apply]
def displacement :=
  (compDisplacement P D).add D

def velocity :=
  ((compDisplacement P1 D).add D1).add $ applyField (P.derivative.compDisplacement D) D1

def acceleration :=
  let A := applyField (P1.derivative.compDisplacement D) D1
  (((((compDisplacement P2 D).add A).add A).add $
    applyField (applyField (P.derivative.derivative.compDisplacement D) D1) D1).add D2).add $
    applyField (P.derivative.compDisplacement D) D2

variable {D} in
theorem displaced_hasFDerivAt t x :
    HasFDerivAt (fun y ↦ y+D t y)
      (ContinuousLinearMap.id ℝ E+fderiv ℝ ⇑(D t) x) x :=
  (hasFDerivAt_id x).add ((smooth D t).differentiable nofun x).hasFDerivAt

end EulerChildParticleTime

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (ε : ℝ) (u : ℝ × E → E) (p : ℝ × E → ℝ) (q : ℝ × E)

namespace EulerSpatialRescaling

@[simps! apply]
def coordinates (ell : ℝ) :=
  prodMap (ContinuousLinearMap.id ℝ ℝ) $ ell⁻¹ • .id ℝ E

section
omit [CompleteSpace E]

def velocity :=
  ell • u (coordinates ell q)

def pressure :=
  ell^2*p (coordinates ell q)

variable {ell u q} in
theorem velocity_hasFDerivAt (hu : DifferentiableAt ℝ u $ coordinates ell q) :
    HasFDerivAt (velocity ell u) (ell • comp (fderiv ℝ u $ coordinates ell q) (coordinates ell)) q :=
  (hu.hasFDerivAt.comp q $ ContinuousLinearMap.hasFDerivAt _).const_smul ell

end

theorem momentumResidual_zero {ell} (hell : ell ≠ 0)
    {u : _ → E} {p} q
    (hu : DifferentiableAt ℝ u $ coordinates ell q)
    (he : momentumResidual u p (coordinates ell q)=0) :
    momentumResidual (velocity ell u) (pressure ell p) q=0 :=
  EulerRescaling.momentumResidual_zero
    (by simp) (inv_mul_cancel₀ hell) hu he

end EulerSpatialRescaling

namespace EulerTimeRescaling

@[simps! apply]
def coordinates :=
  prodMap (ε⁻¹ • ContinuousLinearMap.id ℝ ℝ) $ .id ℝ E

def velocity :=
  ε⁻¹ • u (coordinates ε q)

def pressure :=
  ε⁻¹^2*p (coordinates ε q)

def timeMap (he' : 0 < ε) : C(Icc 0 ε,Icc (0 : ℝ) 1) where
  toFun t := ⟨t/ε,unitInterval.div_mem t.2.1 he'.le t.2.2⟩

end EulerTimeRescaling
end

namespace EulerPacketRadiusPolynomial
open Finset

abbrev coeff := sobolevCoefficientAmplitude LiftAxis 6

def coeffAt {A} [CommSemiring A] [Algebra ℝ A] r c :=
  2^6*c*∑ k ∈ range (6+1), (4*(algebraMap ℝ A (max 1 $ Fintype.card LiftAxis)*r))^k*
    algebraMap ℝ A (k !^2)

@[simp] theorem coeffAt_real r c : coeffAt r c = coeff r c := rfl

end EulerPacketRadiusPolynomial

-- Merged_PacketCorrectionSourceData
section
open Polynomial SpatialCoefficient
variable (D : Data U)

namespace EulerPacketCorrectionCoefficients
open EulerPacketRadiusPolynomial (coeffAt)
variable (hF : ∀ t x, D.F t (-x) = D.F t x) (hM : ∀ t x, D.M t (-x) = D.M t x)
  (z : Domain) {A} [CommSemiring A] [Algebra ℝ A] (κ : ℝ) (hk' : abs κ ≤ 1)

def rawFrame :=
  D.F (D.clamp z.1) z.2.1

def rawInverse :=
  D.FInv (D.clamp z.1) z.2.1

def frameCoefficient : MatrixCoefficient D.T $ rawFrame D :=
  ofClamped D.T_nn D.F

def inverseCoefficient : MatrixCoefficient D.T $ rawInverse D :=
  ofClamped D.T_nn D.FInv

def rawQuadratic i z :=
  κ • comp (rawInverse D z)
    (fderiv ℝ (D.F $ D.clamp z.1) z.2.1 $ single i 1)

def linearCoefficient :=
  ((inverseCoefficient D).comp $ ofClamped D.T_nn D.F₁).smul 2

def quadraticCoefficient i : MatrixCoefficient D.T $ rawQuadratic D κ i :=
  ((inverseCoefficient D).comp
    $ (frameCoefficient D).spatialDerivative $ single i 1).smul κ

theorem norm_sq_lower_of_inverse {A B : EndSpace} {b} (hb : 0 < b)
    (hBA : ∀ v, B (A v) = v) (hB : norm B ≤ b) v :
    b⁻¹^2*norm v^2 ≤ ⟪A.adjoint $ A v, v⟫ := by
  rw [adjoint_inner_left, real_inner_self_eq_norm_sq, ← mul_pow]
  gcongr
  simpa [inv_mul_le_iff₀ hb, hBA] using le_of_opNorm_le B hB $ A v

theorem frame_adjoint_inverse t x v :
    adjoint (D.F t x) (adjoint (D.FInv t x) v) = v :=
  ext_inner_right ℝ $ by simp [adjoint_inner_left, D.inverse_left]

def inverseMetricPaths :=
  let F := frameCoefficient D
  let Ft : MatrixCoefficient D.T _ := ofClamped D.T_nn D.F₁
  (F.adjoint.comp F, (Ft.adjoint.comp F).path + (F.adjoint.comp Ft).path)

def inverseMetricFirstBound :=
  ‖iteratedFDeriv ℝ 1 (translateCoefficientPath (inverseMetricPaths D).1.path) 0‖

def correctionMetricEnvelope (R CI : A) := coeffAt (4*R) $ 3*CI*CI

def correctionLinearEnvelope (R C1 CI : A) := 2*coeffAt (4*R) (6*CI*C1)

def correctionQuadraticEnvelope (R C0 CI : A) := 6*coeffAt (4*R) (3*CI*(C0*R))

def inverseGram :=
  let I := inverseCoefficient D
  I.comp I.adjoint

def metricTower := (inverseGram D).toCoefficientTower

def linearTower :=
  (linearCoefficient D).toCoefficientTower

def quadraticTower i :=
  (quadraticCoefficient D κ i).toCoefficientTower

theorem quadraticTower_apply i t x :
    quadraticTower D κ i t x =
      κ • D.FInv t x.1 ∘L fderiv ℝ (D.F t) x.1 (single i 1) :=
  orbitDerivativePath_apply _ D.F.translation_contDiff .. ▸ rfl


structure CorrectionCoefficientBudget where
  (Rc M B A0 A2 : ℝ)
  Rc_nonneg : 0 ≤ Rc
  M_one_le : 1 ≤ M
  B_nonneg : 0 ≤ B
  A0_nonneg : 0 ≤ A0
  A2_nonneg : 0 ≤ A2
  /-- Uniform cost for the pressure inverse on the retained orders. -/
  pressure_bound : ∀ r ≤ 6, pressureCost D.normalLower B r ≤ M
  /-- The zeroth block controls each base level; positive blocks use the radius. -/
  metric : ∀ s t l, coefficientBlock ((metricTower D).jet s t) 6 l ≤
    if l = 0 then B else Rc^l*l !^2
  linear : ∀ s N ρ, 0 < ρ → 4*M*(ρ*Rc) ≤ 1 → ∀ t,
    weightedCoefficient ((linearTower D).jet s t) 6 N ρ ≤ A0
  quadratic : ∀ κ, abs κ ≤ 1 → ∀ s N ρ, 0 < ρ → 4*M*(ρ*Rc) ≤ 1 → ∀ t,
    (∑ i, weightedCoefficient ((quadraticTower D κ i).jet s t) 6 N ρ) ≤ A2

def correctionData (approximation residual : FieldTower D.T) : Data D.T :=
  ⟨κ, D.m₀, hk', le_of_eq D.m₀_unit, metricTower D, smoothCoefficient_operator_continuous _ (inverseGram D).orbit,
    D.normalLower, D.normalLower_pos, fun t x v ↦ le_of_le_of_eq (norm_sq_lower_of_inverse D.frameBound_pos
      (frame_adjoint_inverse _ _ _) (by simpa using D.frame_norm ..) v) $ by
      simp
      rfl,
    linearTower D, quadraticTower D κ, approximation, residual⟩

def correctionDataOfFields {z r} (Z : Field D.T z) (G : Field D.T r) :=
  correctionData D κ hk' Z.toFieldTower G.toFieldTower

variable (Kc : CorrectionCoefficientBudget D)
def growthCoefficient B0 B1 :=
  let K := inverseMetricPaths D
  let c := D.inverseBound⁻¹
  let first := inverseMetricFirstBound D
  let slope := growthBudgetSlope c first*sobolevEmbeddingConstant 6
  energyConstant (growthBudgetBase c ‖K.2‖ first+slope*B0)
    (slope*metricAmplification c) (norm K.1.path/c) Kc.B Kc.M B0 B1 Kc.A0 Kc.A2 c



include hF in
theorem metricTower_even  t  x :
    metricTower D t (-x) =
      metricTower D t x :=
  congrArg (fun A ↦ A ∘L adjoint A) $ D.inverse_even hF ..

include hF hM in
theorem linearTower_even  t  x :
    linearTower D t (-x) =
      linearTower D t x :=
  congrArg₂ ((2:ℝ) • · ∘L ·) (D.inverse_even hF ..) $ by
    ext
    simp [ofClamped, D.strain_equation, *]

include hF in
theorem quadraticTower_odd t i x :
    quadraticTower D κ i t (-x) =
      -quadraticTower D κ i t x := by
  simp [quadraticTower_apply, D.inverse_even hF, by simpa [*] using @fderiv_comp_smul ℝ _ _ _ _ _ _ _ (D.F t) x.1 $ -1]

end EulerPacketCorrectionCoefficients

namespace EulerPacketCorrectionPrimitive
open EulerPacketCorrectionCoefficients
open EulerPacketRadiusPolynomial (coeffAt)

variable {A} [CommSemiring A] [Algebra ℝ A]

def radiusEnvelope (x : A) := 1+(1+correctionMetricEnvelope x x)*(64*x)+64*x

def multiplierEnvelope (X : A) := 3*coeffAt X X

def termEnvelope X :=
  let v := multiplierEnvelope X
  2*(1+v+9*algebraMap ℝ A productBlockConstant*v)

def pressureEnvelope (X : A) :=
  let p := pressureCostModel ((1+X)^2) $ correctionMetricEnvelope X X
  1+p 5+p 6

def primitiveEnvelope (X : A) :=
  1+(1+X)+X^2+3*X*X*X+2*X*X+correctionMetricEnvelope X X+
    correctionLinearEnvelope X X X+correctionQuadraticEnvelope X X X+radiusEnvelope X+pressureEnvelope X+
    multiplierEnvelope X+termEnvelope X

def primitivePolynomial := primitiveEnvelope (X : Polynomial ℝ)

theorem primitivePolynomial_eval X :
    eval X primitivePolynomial=primitiveEnvelope X := by
  simp [primitivePolynomial, primitiveEnvelope, radiusEnvelope, correctionMetricEnvelope,
    correctionLinearEnvelope, correctionQuadraticEnvelope, pressureEnvelope, productCost,
    coeffAt, eval_finsetSum, multiplierEnvelope, termEnvelope]

attribute [local simp] sobolevCoefficientAmplitude sobolevCoefficientRadius
theorem primitive_components (X : ℝ) (hX : 0 ≤ X) :
    1 ≤ primitiveEnvelope X ∧ 1+X ≤ primitiveEnvelope X ∧
    X^2 ≤ primitiveEnvelope X ∧ 3*X*X*X ≤ primitiveEnvelope X ∧
    2*X*X ≤ primitiveEnvelope X ∧ correctionMetricEnvelope X X ≤ primitiveEnvelope X ∧
    correctionLinearEnvelope X X X ≤ primitiveEnvelope X ∧ correctionQuadraticEnvelope X X X ≤ primitiveEnvelope X ∧
    radiusEnvelope X ≤ primitiveEnvelope X ∧ pressureEnvelope X ≤ primitiveEnvelope X ∧
    multiplierEnvelope X ≤ primitiveEnvelope X ∧ termEnvelope X ≤ primitiveEnvelope X := by
  have : 0 ≤ correctionLinearEnvelope X X X ∧ 0 ≤ correctionQuadraticEnvelope X X X ∧
      0 ≤ multiplierEnvelope X ∧ 0 ≤ termEnvelope X ∧ 0 ≤ correctionMetricEnvelope X X := by
    unfold termEnvelope multiplierEnvelope correctionMetricEnvelope correctionLinearEnvelope correctionQuadraticEnvelope
    simp
    and_intros
    all_goals positivity [productBlockConstant_nonneg]
  casesm* _ ∧ _
  rcases pressureCost_nonneg ((1+X)^2)⁻¹ _ (by positivity) ‹_› with hp
  simp [pressureCost] at hp
  unfold primitiveEnvelope radiusEnvelope pressureEnvelope
  and_intros
  all_goals nlinarith [hp 5, hp 6]

abbrev JetBound {K : Type*} [TopologicalSpace K] (F : ContinuousMap K $ BoundedContinuousFunction Space EndSpace) R C :=
  ∀ n t x, ‖iteratedFDeriv ℝ n (F t) x‖ ≤ C*majorant R 0 n

variable (R C0 C1 CI) (hR : 0 ≤ R) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hCI : 0 ≤ CI)
  (hF : JetBound D.F.field R C0) (hF1 : JetBound D.F₁.field R C1) (hFI : JetBound D.FInv.field R CI)

structure CorrectionBounds (Kc : CorrectionCoefficientBudget D) X : Prop where
  inverse : D.inverseBound ≤ X
  metric : ‖(inverseMetricPaths D).1.path‖ ≤ X
  first : inverseMetricFirstBound D ≤ X
  time : ‖(inverseMetricPaths D).2‖ ≤ X
  radius : Kc.Rc ≤ X
  pressure : Kc.M ≤ X
  base : Kc.B ≤ X
  linear : Kc.A0 ≤ X
  quadratic : Kc.A2 ≤ X


open Finset MatrixCoefficient Field in
def _root_.EulerPacketCorrectionCoefficients.correctionCoefficientBudget : CorrectionCoefficientBudget D :=
  let I := inverseCoefficient D
  let b := correctionMetricEnvelope R CI
  have h4 := mul_nonneg zero_le_four hR
  have h5 := sobolevCoefficientRadius_nonneg _ h4
  have hi' n x := le_trans (tb hR hCI hFI n x) $ by
    unfold majorant
    bound
  have hB : 0 ≤ b := sobolevCoefficientAmplitude_nonneg 6 _ _ h4 $ by positivity
  let r := max 1 $ normalizedCoefficientRadius 6 (4*R) $ 3*CI*CI
  let K := pressureCost D.normalLower b
  have hw {a} {B : MatrixCoefficient D.T a} {c C ρ s N t} (hC : 0 ≤ C) hb (hr' : 0 < ρ) (hg : 4*max 1 (K 6)*(ρ*r) ≤ 1) :=
    have h0 := mul_nonneg (abs_nonneg c) $ by positivity
    have : _ ≤ r := le_max_of_le_right $ le_mul_of_one_le_left h5 $ le_max_left ..
    geom_two (N := N) hr' h5 (sobolevCoefficientAmplitude_nonneg 6 _ _ h4 h0) (by nlinarith [mul_nonneg hr'.le $ le_trans h5 this, le_max_left 1 $ K 6]) fun n _ ↦
      jet_block_bound (smul (comp I B) c) h4 h0 (linear_bound_of_le (L := c • ContinuousLinearMap.id ℝ _) (le_trans (norm_smul_le ..) $ by
        grw [norm_id_le]
        simp) (comp I B).orbit $ pathComposition_bound I.orbit B.orbit h4 hCI hC (c := 0) (d := 0) hi' hb) s 6 n t
  ⟨r, max 1 $ K 6, b, correctionLinearEnvelope R C1 CI, correctionQuadraticEnvelope R C0 CI,
  by positivity, le_max_left .., hB,
  by
    simp [correctionLinearEnvelope]
    positivity,
  by
    simp [correctionQuadraticEnvelope]
    positivity,
  fun r hr ↦ le_max_of_le_right $ monotone_nat_of_le_succ (fun n ↦ by
    simp
    linarith [pressureCost_nonneg _ _ D.normalLower_pos hB n, inv_pos.2 D.normalLower_pos,
      mul_nonneg (productCost_nonneg hB n) $ sq_nonneg $ K n]) hr,
  by
    intros
    apply le_trans $ jet_block_bound (inverseGram D) h4 (by positivity) (pathComposition_bound I.orbit I.adjoint.orbit h4 hCI hCI (c := 0) hi' $ I.adjoint_bound hi') ..
    unfold majorant r normalizedCoefficientRadius
    split_ifs with hl
    simp_all [b, correctionMetricEnvelope]
    grw [← le_max_right, mul_pow, ← le_self_pow₀ (le_max_left 1 _) hl, ← le_max_right, add_zero, ← mul_assoc],
  by
    intros
    exact le_trans (hw hC1 (tb hR hC1 hF1 · · |>.trans $ by
      unfold majorant
      bound) ‹_› ‹_›) $ by
        simp [correctionLinearEnvelope]
        linarith,
  by
    intros
    exact le_trans (sum_le_sum fun i _ ↦ hw (mul_nonneg hC0 hR) (by
        intros
        erw [funext $ orbitDerivativePath_translation _ D.F.translation_contDiff _]
        grw [norm_iteratedFDeriv_clm_apply_const (D.F.translation_contDiff.contDiffAt.fderiv_right le_rfl) natCastLeInftyPS, norm_iteratedFDeriv_fderiv, tb hR hC0 hF, mul_assoc]
        simp
        gcongr
        apply majorant_one_le_radius_four _ hR) ‹_› ‹_›) $ by
          simp [correctionQuadraticEnvelope]
          ring_nf
          gcongr
          exact mul_le_of_le_one_left hCI ‹_›⟩

open MatrixCoefficient BoundedContinuousFunction ContinuousMap in
theorem correctionBudget_bounds X (hX : 1 ≤ X)
    (hRX : R ≤ X) (hC0X : C0 ≤ X) (hC1X : C1 ≤ X) (hCIX : CI ≤ X) :
    CorrectionBounds D (correctionCoefficientBudget D R C0 C1 CI hR hC0 hC1 hCI hF hF1 hFI)
      (primitiveEnvelope X) := by
  have hF0 t x := le_trans (by simpa [majorant] using hF 0 t x) hC0X
  rcases tb hR hC0 hF with ht
  obtain ⟨hm,hm0⟩ : correctionMetricEnvelope R CI ≤ correctionMetricEnvelope X X ∧ 0 ≤ correctionMetricEnvelope R CI := by
    simp [correctionMetricEnvelope]
    constructor
    gcongr
    positivity
  rcases D.normalLower_inv_le_of_frame (by linarith) hF0 with hc
  rcases pressureCost_nonneg _ _ D.normalLower_pos hm0 with hp
  have h q : pressureCost D.normalLower (correctionMetricEnvelope R CI) q ≤ pressureCostModel ((1+X)^2) (correctionMetricEnvelope X X) q := by
    induction q
    all_goals simp
    gcongr
    rename_i q _
    have := productCost_nonneg hm0 q
    have := hp q
    gcongr
    linarith
    apply productCost_nonneg
    linarith
    clear * - hm
    induction q
    all_goals unfold productCost
    all_goals gcongr
  obtain ⟨-,hiX,hmX,hfX,htX,hbX,hlX,hqX,hrX,hpX,-⟩ := primitive_components X $ by linarith
  unfold radiusEnvelope pressureEnvelope at *
  refine ⟨le_trans (add_le_add le_rfl $ coefficientPath_norm_le hCI $ by simpa [majorant] using hFI 0) ?_,
    le_trans ((norm_le _ ?_).2 fun t ↦ norm_le_of_nonempty.2 (le_of_eq_of_le (norm_adjoint_comp_self _) $ mul_self_le_mul_self (norm_nonneg _) $ hF0 t ·)) ?_,
    le_trans (pathComposition_bound (frameCoefficient D).adjoint.orbit D.F.translation_contDiff hR hC0 hC0 ((frameCoefficient D).adjoint_bound ht) ht 1 0) $ le_trans ?_ hfX,
    le_trans ((norm_le _ ?_).2 fun t ↦ norm_le_of_nonempty.2 fun x ↦ le_trans (norm_add_le_of_le (opNorm_comp_le (D.F₁ t x).adjoint _) $ opNorm_comp_le (D.F t x).adjoint _) $ by
      simp [frameCoefficient, ofClamped]
      grw [hF0, (by simpa [majorant] using hF1 0 t x : norm _ ≤ C1), hC1X]
      linarith) htX,
    max_le ?_ $ le_trans (mul_le_mul_of_nonneg
      (max_le ?_ $ le_add_of_nonneg_of_le zero_le_one hm) (by
        norm_num
        linarith : _ ≤ 64*X)
      ?_ ?_) ?_,
    max_le ?_ ?_,
    le_trans hm hbX,
    le_trans ?_ hlX,
    le_trans ?_ hqX⟩
  all_goals first | linarith [h 6, h 5, hp 5] | positivity | simp [correctionCoefficientBudget, correctionLinearEnvelope, correctionQuadraticEnvelope, majorant]
                                                             gcongr

end EulerPacketCorrectionPrimitive

end

-- Merged_PacketScalarPressureGradient
namespace EulerPacketPressure

open Finset EulerCylinderSmoothOrbit

@[simp] def angularPressure (m : Space) p z := (pressureJet p z).2 angleDirection • m

structure GradientWitness (T κ : ℝ) m (p : ScalarField) where
  smooth : ∀ t : EvolutionInterval T, ContDiff ℝ ∞ fun y ↦ p (t,y)
  field : Field T fun z ↦ κ • pressureGradient p z + angularPressure m p z
  gradient_mem : ∀ t, field t ∈ gradientSpace κ m

variable {T : ℝ}

namespace GradientWitness

variable {m : Space} {p : ScalarField}

def changeTime {T'} (G : GradientWitness T κ m p) (h : T = T') :
    GradientWitness T' κ m p := h ▸ G

def ofProfiles {O} {a} N r
    (h : a.meanPressure = 0) (G : GradientWitness T κ m a.highPressure)
    (H : ∀ i, 2 ≤ i → GradientWitness T κ m (profiles O a i).meanPressure ×
      GradientWitness T κ m (profiles O a i).highPressure) :
    GradientWitness T κ m $ fieldSum (N+1) r $ assembledPressure N $ profiles O a := by
  let add {p q} (G : GradientWitness T κ m p) c (H : GradientWitness T κ m q) :
    GradientWitness T κ m $ p+c • q :=
    ⟨fun t ↦ (smooth G t).add $ (smooth H t).const_smul c,
      (G.field.add $ H.field.smul c).congr fun t x θ ↦ by
        simp [pressureGradient_eq_spatialDual, pressureJet_angle,
          (((smooth G t).differentiable nofun _).hasFDerivAt.fun_add $ ((smooth H t).differentiable nofun _).hasFDerivAt.const_mul c).fderiv]
        module,
      fun t ↦ add_mem (gradient_mem G t) $ SMulMemClass.smul_mem c $ H.gradient_mem t⟩
  suffices GradientWitness T κ m $ evaluate N r fun i ↦ (profiles O a i).meanPressure + r • (profiles O a i).highPressure by
    convert this using 1
    ext
    simpa [fieldSum, assembledPressure, evaluate, mul_sum, sum_add_distrib, mul_left_comm] using congrFun (evaluate_assemble (V := ScalarField) N r _ _) _
  induction N
  simpa [evaluate] using add G (-1) G
  rename_i n ih
  rw [evaluate, sum_range_succ]
  apply add ih _
  cases n
  simpa [h, sub_smul] using add G (r-1) G
  exact add (H _ le_add_self).1 r (H _ le_add_self).2

end GradientWitness

variable {p : ScalarField} {q : IccPath T (CylinderL2 ℝ)} (hq : CylinderOrbitSmooth q)
    (he : ∀ (t : EvolutionInterval T) x θ, p (t,(x,θ)) = scalarPointField q hq t (x,(θ : AddCircle period)))

def angularGradientField m :
    Field T $ angularPressure m p :=
  (scalarDerivativeField p q hq he 0 $ toSpanSingleton ℝ m).congr $ by
    simp [pressureJet_angle]

namespace GradientWitness
variable {m : Space}

def compact
    S (hS : IsCompact S)
    (hz : ∀ (t : EvolutionInterval T) x, x ∉ S → ∀ θ, p (t,(x,θ)) = 0) :
    GradientWitness T κ m p :=
  let lg := ((scalarGradientField p q hq he).smul κ).add $ angularGradientField hq he m
  ⟨scalarRaw_smooth p q hq he, lg,
    fun t ↦ by
      refine testGradient_mem κ m ⟨_, ⟨.intro (hS.prod isCompact_univ) ?_, scalarPointField_smooth q hq t⟩, (pointField_ae lg.orbit t).trans $ .of_eq ?_⟩
      rintro ⟨x, theta'⟩ h
      induction theta' using QuotientAddGroup.induction_on
      rw [← he, hz]
      simp_all
      ext ⟨x, theta'⟩ i
      induction theta' using QuotientAddGroup.induction_on
      simp [← lg.raw_eq, pressureGradient_eq_spatialDual, pressureJet_angle, he, coverField_fderiv, fun L : StrongDual ℝ Space ↦ by simpa [inner_single_right, -toDual_symm_apply] using toDual_symm_apply (x := single i 1) (y := L)]
      ac_rfl⟩

end GradientWitness

end EulerPacketPressure

-- Merged_PacketCoordinateJets
namespace EulerPacketCoordinates

open EulerPacketCorrectionCoefficients EulerPacketPressure

variable (D : Data U)

def coordinate (k : ℝ) (W : VectorField) :=
  fun z ↦ k • rawInverse D z (W z)

def inverseTimeCoefficient : MatrixCoefficient D.T fun z ↦ D.inverseDerivative (D.clamp z.1) z.2.1 :=
  ⟨D.inverseDerivative, D.inverseDerivative_orbit, by simp⟩

-- Merged_PacketCoordinateResidual

/-! Exact coordinate normalization of the actual packet residual.  The
linear, metric, and derivative-free quadratic coefficients are precisely
those constructed in `PacketSourceCorrectionCoefficients`. -/

def algebraic κ (Z : VectorField) z :=
  ∑ i, (Z z) i • rawQuadratic D κ i z (Z z)

def coordinatePressure (k : ℝ) p z :=
  k • pressureGradient p z + k^2 • ((pressureJet p z).2 angleDirection • D.m₀)

theorem algebraic_formula  κ  Z  z :
    algebraic D κ Z z =
      κ • rawInverse D z
        (fderiv ℝ (fun x ↦ rawFrame D (z.1,x,z.2.2)) z.2.1 (Z z) $ Z z) := by
  nth_rw 1 [← sum_components $ Z z]
  simp [algebraic, rawQuadratic, rawFrame, component, basisVector, Finset.smul_sum, smul_comm κ]

section
variable {W Wt} (G : Field D.T W) (Gt : Field D.T Wt) (k)

def coordinateField : Field D.T $ coordinate D k W :=
  ((inverseCoefficient D).multiply G).smul k

theorem coordinateField_time (hW : TimeDerivative D.T_nn G Gt) :
    TimeDerivative (raw_t := fun z ↦ k •
      (D.inverseDerivative (D.clamp z.1) z.2.1 (W z) + rawInverse D z (Wt z)))
      D.T_nn (coordinateField D G k)
      ((((inverseTimeCoefficient D).multiply G).add $ (inverseCoefficient D).multiply Gt).smul k) := by
  apply_rules [TimeDerivative.smul, fullProduct_hasDerivWithinAt, D.inverse_hasDerivWithinAt]

end

variable (k) (hk : k ≠ 0) {p : ScalarField} (G : GradientWitness D.T k⁻¹ D.m₀ p)

def pressureField :
    Field D.T $ coordinatePressure D k p :=
  (G.field.smul $ k^2).congr $ by simp [coordinatePressure, smul_smul, sq, hk]

theorem pressureField_mem
     t :
    pressureField D k hk G t ∈ gradientSpace k⁻¹ D.m₀ :=
  SMulMemClass.smul_mem _ $ G.gradient_mem t

end EulerPacketCoordinates
-- Merged_MeanPacketZeroForcing
namespace EulerMeanPacketProvider.Forcing

variable {D raw} (G : Forcing D raw)

theorem pressureGradient_eq (t : EvolutionInterval D.T) x θ :
    pressureGradient G.scalar (t,x,θ) =
      adjoint (D.F (D.clamp t) x) (G.pressureForce (t,x,θ)) := by
  rw [pressureGradient, pressureJet_spatial_derivative, ← gradient]
  exact (pressureScalar_spec G.pressureForcePath_orbit G.pressureForcePath_gradient $ D.clamp t).2 x
  apply (G.scalar_spatial_smooth t).differentiable nofun

open EulerPacketPressure Submodule EulerMeanHarmonic EulerVectorCalculus in
def pressureGradientWitness κ m :
    GradientWitness D.T κ m G.scalar :=
  ⟨(scalar_spatial_smooth G ·), (((G.pressureForceForcing.multiply $ D.F.map realAdjoint).toCylinderField.congr
    G.pressureGradient_eq).smul κ).congr fun t x θ ↦ by
      simp [scalar_angle_jet G],
    fun t ↦ by
      apply topologicalClosure_minimal _ (?_ : span ℝ gradientGenerators ≤ (gradientSpace κ m).comap (κ • embedding).toLinearMap) $ (gradientSpace_closed κ m).preimage (κ • embedding).continuous
      have := pressureForcePath_gradient G t
      erw [← multiplier_adjoint _ (adjointField $ D.F t) fun _ ↦ rfl] at this
      unfold multiply
      exact this
      refine span_le.2 fun u ⟨w,hfc,hfs',hu⟩ ↦ testGradient_mem κ m ⟨(w ·.1),
        ⟨(isProperMap_fst_of_compactSpace.isCompact_preimage hfc).of_isClosed_subset
          (isClosed_tsupport _) (tsupport_comp_subset_preimage w continuous_fst), fun _ ↦ by
            unfold localLift
            fun_prop⟩, ?_⟩
      filter_upwards [Lp.coeFn_smul κ $ embedding u, (lift_ae u).trans $ Measure.quasiMeasurePreserving_fst.ae hu] with z hs hl
      ext i
      simp [hs, hl, liftedGradient, (show HasFDerivAt (localLift (w ·.1) z) _ 0 from (hfs'.differentiable nofun _).hasFDerivAt.comp
          _ $ hasFDerivAt_fst.const_add z.1).fderiv, gradient_coordinate, partialDerivative]⟩
end EulerMeanPacketProvider.Forcing
-- Merged_PacketSourcePropagator
namespace EulerMeanPacketProvider
open SobolevData
structure Budget (D : Data) (q : ℕ) (R : ℝ) extends SobolevData D LiftAxis q R where
  forcing_one : 1 ≤ Cf
  forcing_time : sqrt D.T ≤ Cf

def Data.frameCoefficient (D : Data) : MatrixCoefficient D.T
    fun z ↦ F D (clamp D z.1) z.2.1 :=
  SpatialCoefficient.ofClamped D.T_nn D.F

namespace Budget

variable {D q R} (B : Budget D q R)

def velocityCost := B.velocityAmplitude
def derivativeCost := B.derivativeAmplitude
def pressureGradientCost  := 3*sobolevCoefficientAmplitude LiftAxis q B.Rc B.CF*B.pressureAmplitude

theorem coefficient_radius_nonneg : 0 ≤ B.Rc := by linarith [B.radius_lower]

theorem radius_bounds : 1 ≤ R ∧ sobolevCoefficientRadius LiftAxis B.Rc ≤ R := by
  constructor
  all_goals nlinarith [sobolevCoefficientRadius_nonneg (ι := LiftAxis) _ B.coefficient_radius_nonneg, B.inverse_cost_lower, B.radius_budget]

theorem costs_nonneg : 0 ≤ velocityCost B ∧ 0 ≤ derivativeCost B ∧
    0 ≤ B.pressureAmplitude ∧ 0 ≤ pressureGradientCost B := by
  rcases B with ⟨⟨⟩⟩
  unfold velocityCost derivativeCost pressureGradientCost velocityAmplitude derivativeAmplitude pressureAmplitude sobolevCoefficientAmplitude sobolevCoefficientRadius traceCost
  and_intros
  all_goals positivity [D.T_pos]

end Budget
end EulerMeanPacketProvider

-- Merged_SmoothL2GevreyCalculus
namespace EulerGevrey

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def HasSupBound (f : E → V) C R :=
  ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ C*R^n*n !^2

variable {f : E → V} {C R}
theorem HasSupBound.mono {D S} (h : HasSupBound f C R) (hC : 0 ≤ C) (hR : 0 ≤ R) (hCD : C ≤ D) (hRS : R ≤ S) :
    HasSupBound f D S := by
  intro n x
  grw [h n]
  bound

theorem HasSupBound.derivative (h : HasSupBound f C R) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    HasSupBound (fderiv ℝ f) (C*R) $ 4*R := by
  intro n x
  grw [norm_iteratedFDeriv_fderiv, h _]
  simpa [majorant,mul_assoc] using
    mul_le_mul_of_nonneg_left (majorant_one_le_radius_four R hR n) hC

end EulerGevrey

namespace EulerPacketParentLabelBounds
open Finset
def direction (i : Fin 3) : Space := single i 1

def embeddingCost := sobolevEmbeddingConstant 3 * √period

theorem embeddingCost_nonneg : 0 ≤ embeddingCost :=
  mul_nonneg (sobolevEmbeddingConstant_nonneg 3) $ sqrt_nonneg _

variable (u) (hu : SmoothOrbit u) (f) (hf : ContDiff ℝ ∞ f) (hrep : ⇑u =ᵐ[volume] f) (K : ℝ) (hK : 0 ≤ K) (hb : ∀ n, block direction 6 (translation · u) n 0 ≤ K^(n+1)*n !^2)
def coefficientRadius := max 1024 $ 4*K
def gradientAmplitude := embeddingCost*K^2
def frameAmplitude := 1+gradientAmplitude K

theorem coefficientRadius_nonneg : 0 ≤ coefficientRadius K := le_max_of_le_left $ by norm_num
theorem gradientAmplitude_nonneg : 0 ≤ gradientAmplitude K :=
  mul_nonneg embeddingCost_nonneg $ sq_nonneg K
theorem frameAmplitude_nonneg : 0 ≤ frameAmplitude K :=
  add_nonneg zero_le_one $ gradientAmplitude_nonneg K

include hu hf hrep hb hK in
theorem field_gradient_gevrey :
    HasSupBound (fderiv ℝ f) (embeddingCost*K*K) (4*K) := by
  have := embeddingCost_nonneg
  apply HasSupBound.derivative _ (by positivity) hK
  intro n x
  grw [mul_assoc embeddingCost, ← pow_succ' K, mul_assoc, ← representative_unique (hu := hu) hf.continuous hrep, multilinear_norm_le_coordinate_sum,
    ← hb, block, mul_sum]
  gcongr
  change ‖wordDerivative direction _ _ x‖ ≤ _
  grw [representative_word, ← pointEvaluation_ordinary, le_opNorm, ordinarySobolev_norm_le, multilinear_norm_le_coordinate_sum, EulerSobolevJointEvaluation.pointEvaluation_norm_le, ← mul_assoc, ← embeddingCost, ← funext $ ordinaryWord_translation direction u hu w]
  gcongr
  exact baseSize_mono direction _ 0 le_add_self

def HasLabelBound K (A : SmoothL2Field Space) :=
  ∀ n, block direction 6 (translation · A.toLp) n 0 ≤
    K^(n+1)*n !^2

end EulerPacketParentLabelBounds
open EulerPacketParentLabelBounds
namespace EulerPacketParentMeanCoercivity

def gramInverseEnvelope (C : ℝ) := (3*C^2+1)^2

def inverseEnvelope C C1 :=
  let g := gramInverseEnvelope C
  2*(1+(2*g^2*C^2*C1+g*C1)+g*C)^2


theorem zb {α} {F : α → Space → EndSpace} {C R}
    (h : HasUniformSpatialMajorant F R C) t x : ‖F t x‖ ≤ C := by
  simpa [majorant] using h 0 t x

theorem ibc2 {q I J R C D D'} (hI : 0 ≤ I) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (hIJ : I ≤ J) (hDD : D ≤ D') :
    1 ≤ inverseBlockCost LiftAxis q I R C D ∧ inverseBlockCost LiftAxis q I R C D ≤ inverseBlockCost LiftAxis q J R C D' := by
  rcases @sobolevCoefficientAmplitude_nonneg LiftAxis _ q R C hR hC with h
  unfold inverseBlockCost
  bound [sobolevInverseCost_nonneg I _ hI h q, sobolevInverseCost_mono hI h hIJ le_rfl q]

end EulerPacketParentMeanCoercivity
open EulerPacketParentMeanCoercivity
namespace EulerPacketParentTransverseCosts
open EulerTransverseCoefficientGevrey EulerTransverseFixedSobolev EulerTimeLpGramGevrey
def curvatureAmplitude (C C2 : ℝ) := 27*C^2*C2

def historyCost q T R C C1 C2 :=
  inverseBlockCost LiftAxis q (inverseEnvelope C C1) R
    (formCost T C C1 $ curvatureAmplitude C C2)
    $ forcingBlockAmplitude LiftAxis q T R C C1 1

def accelerationCost q R C C1 V :=
  inverseBlockCost LiftAxis q (gramInverseEnvelope C) R (3*C^2)
    $ accelerationBlockAmplitude LiftAxis q R C C1 1 V

def inverseRadius R C :=
  2*(1+gramInverseEnvelope C*(3*C^2+2))*(R+1)

def forwardCost q S Ti R C C1 Cp :=
  forwardSobolevCost LiftAxis q S Cp (Ti+2)
    (forcingCost LiftAxis q (inverseRadius R C) C)
    (18*inverseRadius R C*C*C1) $ 4*inverseRadius R C

abbrev historyRadius q Ti R C C1 cost :=
  1+2*(cost+accelerationCost q R C C1 1+
    accelerationCost q R C C1 (Ti+2))*(sobolevCoefficientRadius LiftAxis R+1)

def radius q T S Ti R C C1 C2 Cp :=
  historyRadius q Ti R C C1 (historyCost q T R C C1 C2)+
    sobolevCoefficientRadius LiftAxis (4*inverseRadius R C)+
    2*forwardCost q S Ti R C C1 Cp*(sobolevCoefficientRadius LiftAxis (4*inverseRadius R C)+1)

theorem inverseRadius_nonneg R C (hR : 0 ≤ R) : 0 ≤ inverseRadius R C := by
  unfold inverseRadius gramInverseEnvelope
  positivity

theorem irb2 {R C c} (hR : 0 ≤ R) (hi : c⁻¹ ≤ (1+3*C^2)^2) :
    2*gramCost c C 1*(R+1) ≤ inverseRadius R C := by
  unfold gramCost inverseRadius gramInverseEnvelope
  grw [hi]
  linarith

theorem traceCost_le {T Ti} (hT : 0 < T) (hT1 : T ≤ 1) (hi : T⁻¹ ≤ Ti) :
    traceCost T ≤ Ti+2 := by
  unfold traceCost
  grw [sqrt_le_one.2 hT1]
  linarith

variable {R C E : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C) (hC1 : 0 ≤ E)
include hR hC hC1
theorem acc {q c V W} (hc : 0 < c) (hi : c⁻¹ ≤ gramInverseEnvelope C) (hV : 0 ≤ V) (hVW : V ≤ W) :
    1 ≤ gramBlockCost LiftAxis q c R C (accelerationBlockAmplitude LiftAxis q R C E 1 V) ∧ gramBlockCost LiftAxis q c R C (accelerationBlockAmplitude LiftAxis q R C E 1 V) ≤ accelerationCost q R C E W := by
  unfold accelerationCost accelerationBlockAmplitude sobolevCoefficientAmplitude sobolevCoefficientRadius
  apply ibc2
  any_goals positivity
  assumption
  gcongr

theorem fwd3 q {S Ti Cp} V (hS : 0 ≤ S) (hTi : 0 ≤ Ti) (hCp : 0 ≤ Cp) (hV : V ≤ Ti+2) :
    0 ≤ sobolevCoefficientRadius LiftAxis R ∧ 0 ≤ sobolevCoefficientRadius LiftAxis (4*inverseRadius R C) ∧ 0 ≤ forwardCost q S Ti R C E Cp ∧ forwardSobolevCost LiftAxis q S Cp V (forcingCost LiftAxis q (inverseRadius R C) C*1) (18*inverseRadius R C*C*E) (4*inverseRadius R C) ≤ forwardCost q S Ti R C E Cp := by
  unfold forwardCost forwardSobolevCost forcingCost forwardSobolevAmplitude sobolevCoefficientAmplitude frozenAmplitude sobolevCoefficientRadius inverseRadius gramInverseEnvelope
  split_ands
  positivity
  positivity
  apply add_nonneg zero_le_one $ mul_nonneg (sobolevInverseCost_nonneg ..) _
  all_goals try positivity
  simp
  gcongr
  apply sobolevInverseCost_nonneg
  positivity
  positivity

end EulerPacketParentTransverseCosts
open EulerPacketParentTransverseCosts
namespace EulerPacketParentMeanBudget
open EulerMeanBoundary EulerMeanFixedSobolevGevrey EulerMeanPacketProvider EulerMeanSourceFixedInverse
variable (q : ℕ)
def weakCost T R C C1 C2 L :=
  inverseBlockCost LiftAxis q (inverseEnvelope C C1) R
    (operatorAmplitude T C C1 (curvatureAmplitude C C2) C1 scaledBoundaryOperatorAmplitude L)
    $ forcingBlockAmplitude LiftAxis q T R C C1 1

def radius T Ti R C C₁ C2 L :=
  historyRadius q Ti R C C₁ $ weakCost q T R C C₁ C2 L

open EulerPacketCorrectionPrimitive (JetBound) in


def _root_.EulerPacketParentLabelBudgets.meanBudget (D : EulerMeanPacketProvider.Data) q
    Ti K (hT : D.T ≤ 1) (hTi : D.T⁻¹ ≤ Ti)
    (hb : PProd (JetBound D.F.field (coefficientRadius K) $ frameAmplitude K) $
      PProd (JetBound D.F₁.field (coefficientRadius K) $ gradientAmplitude K) $
        JetBound D.F₂.field (coefficientRadius K) (gradientAmplitude K))
    (hdet : ∀ t x, (operatorMatrix $ D.F t x).det = 1)

:=
  let R := coefficientRadius K
  let C := frameAmplitude K
  let E := gradientAmplitude K
  have hR0 := coefficientRadius_nonneg K
  have hC := frameAmplitude_nonneg K
  have hC1 := gradientAmplitude_nonneg K
  have hT0 := D.T_pos
  have := sobolevCoefficientRadius_nonneg (ι := LiftAxis) R hR0
  have hGram := by
    simp [meanFrameCoercivity, gramInverseEnvelope]
    grw [operatorPath_norm_le, coefficientInverse_norm_le hdet D.inverse_left $ zb hb.1]
  have ho := by
    unfold sobolevCoefficientAmplitude operatorAmplitude scaledBoundaryOperatorAmplitude curvatureAmplitude
    positivity
  have hi0 := inv_nonneg.mpr D.fixedCoercivity_pos.le
  have weak_le {S S' a b : ℝ} M : M = 1+S*(a+b) → 0 ≤ S' → S' ≤ S → 0 ≤ a → 0 ≤ b →
      S'*a ≤ M ∧ S'*b ≤ M ∧ 1 ≤ M := by
    intros
    and_intros
    all_goals nlinarith
  have hk := D.frameLower_pos
  have hw := weak_le (weakCost q D.T R C E E D.L) rfl (sobolevInverseCost_nonneg _ _ hi0 ho q) (sobolevInverseCost_mono hi0 ho (by
    simp [sourceFixedCoercivity, fixedCoercivity]
    unfold EulerTimeH1FrameTransport.transportCost
    grw [solenoidalFrame_norm_le, solenoidalFrame_norm_le, operatorPath_norm_le, operatorPath_norm_le, coefficientPath_norm_le hC $ zb hb.1, coefficientPath_norm_le hC1 $ zb hb.2.1, hT, hGram]
    unfold inverseEnvelope
    linarith) le_rfl q) ho $ by
    unfold forcingBlockAmplitude sobolevCoefficientAmplitude
    positivity
  have := acc hR0 hC hC1 hk hGram zero_le_one le_rfl
  have := acc hR0 hC hC1 hk hGram (traceCost_nonneg _ hT0.le) $ traceCost_le hT0 hT hTi
  show Budget D q (radius q D.T Ti R C E E D.L) by
    refine ⟨⟨R, _, C, E, curvatureAmplitude C E, E, 1, le_max_left .., hw.2.2, hC, hC1, by
      unfold curvatureAmplitude
      positivity, hC1, zero_le_one, hw.1, hw.2.1, ?_, ?_, ?_, hb.1, hb.2.1, coefficientCurvature_bound hdet D.second_equation hR0 hC hC1 hb.1 hb.2.2, funext D.derivative_initial ▸ (hb.2.1 · _)⟩, le_rfl, sqrt_le_one.2 hT⟩
    all_goals
      unfold radius
      nlinarith
end EulerPacketParentMeanBudget
def EulerPacketSourcePropagator.physicalRhs (D : Data U) t x w :=
  -D.M t x w+
    (2*⟪D.normal t x,D.M t x w⟫/‖D.normal t x‖^2) • D.normal t x

namespace EulerPacketPrimaryFactorization
open EulerPacketSourcePropagator HistoryData

variable (D : Data U) (x)

/-- The operator evaluates definitionally to the pointwise momentum right-hand side. -/
def physicalGenerator : IccPath D.T EndSpace where
  toFun t := (-(D.M t x)+(2/‖D.normal t x‖^2) •
    ((rankOne ℝ (D.normal t x) $ D.normal t x).comp $ D.M t x)).copy
    (physicalRhs D t x)
    $ by
      ext
      simp [physicalRhs]
      ring
  continuous_toFun := by
    simp_rw [ContinuousLinearMap.copy_eq, rankOne_def]
    fun_prop (disch :=
      intro t
      simpa using normal_ne_zero t x)

theorem physicalGenerator_apply t v :
    physicalGenerator D x t v = -D.M t x v+
      (2*⟪D.normal t x,D.M t x v⟫/‖D.normal t x‖^2) • D.normal t x := rfl

end EulerPacketPrimaryFactorization
namespace EulerPacketSourcePropagator
open EulerLpSupportedConstructedEvolution EulerSourceForwardCoefficient EulerLinearFundamentalExistence HistoryData

variable [CompleteSpace U] (D : Data U)

def propagator t s x :=
  let F := fundamentalPath D.T_nn
    $ sourceGenerator D.frameDerivative D.frameLower_pos D.frame_lower
  (F.forward t * F.backward s) x

def physical s x v t :=
  D.frame (D.clamp t) x $ propagator D (D.clamp t) s x v

variable (s t) (x) (v) (S : Set Space) (g : EvolutionInterval D.T → ℝ)
theorem physical_tangent :
    ⟪D.normal t x,physical D s x v t⟫ = 0 := by
  simpa [physical] using D.frame_tangent ..

theorem physical_hasDerivWithinAt :
    HasDerivWithinAt (physical D s x v) (physicalRhs D t x $ physical D s x v t)
      (EvolutionInterval D.T) t :=
  have hb := physical_velocity_balance _ _ _ (normal_ne_zero t x) (D.frame_tangent t x) (D.frame_range t x) (D.frame_strain t x) (propagator D t s x v) (sourceGenerator D.frameDerivative D.frameLower_pos D.frame_lower t x $ propagator D t s x v) 0 $ by simp [sourceGenerator_apply, gram_inverse_apply]
  ((D.frame_derivative t t.property x).clm_apply $ (fundamental_pointwise_derivative _ _ _ t t.2 x).clm_apply $ hasDerivWithinAt_const ..).congr_deriv $ by
    simp [physical, extendPath, propagator, physicalRhs] at hb ⊢
    linear_combination (norm := module) hb

def PhysicalGrowth C :=
  ∀ x ∈ S, ∀ w : ℝ → Space,
    (∀ t, HasDerivWithinAt w (physicalRhs D t x $ w t) (EvolutionInterval D.T) t) →
    ⟪D.normal ⟨0,le_rfl,D.T_nn⟩ x,w 0⟫ = 0 →
    ∀ t s : EvolutionInterval D.T, s ≤ t → ‖w t‖ ≤ C*g t/g s*‖w s‖

variable {g} in
theorem propagator_bound_of_deformation (hg : ∀ t, 0 < g t) {C F} (hC : 0 ≤ C) (hF : 0 ≤ F) (hphysical : PhysicalGrowth D S g C) (hdet : ∀ t x, x ∈ S → (operatorMatrix $ D.F t x).det = 1) (hframe : ∀ t x, x ∈ S → ‖D.F t x‖ ≤ F) t s (hst : s ≤ t) x (hx : x ∈ S) :
    ‖propagator D t s x‖ ≤ 3*F^3*C*g t/g s :=
  have := hg t
  have := hg s
  opNorm_le_bound _ (by positivity) fun v ↦ by
    rcases hphysical x hx _ (physical_hasDerivWithinAt D s · x v) (physical_tangent ..) t s hst with hp
    simp [physical] at hp
    grw [← D.R.norm_map, ← Submodule.norm_coe, ← D.inverse_left t x $ D.R _, le_opNorm, inverse_eq_adjugate (hdet t x hx) $ D.inverse_left t x, adjugate_norm, hframe t x hx, hp, le_opNorm, hframe s x hx]
    ring_nf
    simp [propagator, FundamentalPath.forward_backward, Submodule.norm_coe]


end EulerPacketSourcePropagator
namespace EulerPacketParentPhysicalBudgets
def halfBall := {x : Space | norm x ≤ 1/2}

def physicalCost K Cp := 3*frameAmplitude K^3*Cp

theorem physicalCost_nonneg K Cp (hCp : 0 ≤ Cp) : 0 ≤ physicalCost K Cp := by
  unfold physicalCost
  positivity [frameAmplitude_nonneg K]

end EulerPacketParentPhysicalBudgets

-- Merged_SmoothL2Gevrey
namespace EulerLpTranslation.SmoothL2Field


/-! Ordinary spatial L² tensor bounds imply the actual classical label
Sobolev word bounds. The finite Sobolev order contributes only a fixed
polynomial amplitude and one fixed enlargement of the radius. -/



variable (A : SmoothL2Field V)
def HasJetBound C R :=
  ∀ n, ‖jetLp A n‖ ≤ C*R^n*n !^2

theorem norm_jetLp n :
    ‖jetLp A n‖ = (eLpNorm (iteratedFDeriv ℝ n A) 2 volume).toReal :=
  Lp.norm_toLp ..

variable {A}
theorem HasJetBound.mono {C R D S}
    (h : HasJetBound A C R) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hCD : C ≤ D) (hRS : R ≤ S) : HasJetBound A D S := by
  intro n
  grw [h n]
  bound

theorem classicalBlockSize_of_jet_bound {ι} [Fintype ι]
    (directions : ι → Space) (hd : ∀ i, ‖directions i‖ ≤ 1)
    q (A : SmoothL2Field V) C {R} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : HasJetBound A C R) n :
    block directions q (translation · A.toLp) n 0 ≤
      sobolevCoefficientAmplitude ι q R C*
        sobolevCoefficientRadius ι R^n*n !^2 := by
  rw [mul_assoc]
  exact le_trans (le_mul_of_one_le_left (block_nonneg ..) $ one_le_pow₀ one_le_two) $
      coefficientBlock_of_tensor_bound hd A.translation_contDiff hR hC
        (fun j a ↦ by
          grw [norm_iteratedFDeriv_translation_le A, hb j, mul_assoc]
          rfl) n 0

variable (f : Space → Space) (hf : ContDiff ℝ ∞ f) (hmp : MeasurePreserving f volume volume) (B R) (hB : 0 ≤ B) (hR : 0 ≤ R) (hfb : ∀ n, 0 < n → ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ B*R^n*n !^2) (A : SmoothL2Field V) (C S) (hC : 0 ≤ C) (hS : 0 ≤ S) (ha : HasJetBound A C S)

def composeField : SmoothL2Field V :=
  ⟨A ∘ f, A.smooth.comp hf, (estimate · |>.1)⟩
where
  estimate n :=
    have he := funext (iteratedFDeriv_comp (x := ·) A.smooth.contDiffAt hf.contDiffAt (i := n) natCastLeInftyPS)
    he ▸ EulerGevreyJetCompositionLp.composition_memLp_and_bound hmp n
      (he ▸ (A.smooth.comp hf).continuous_iteratedFDeriv natCastLeInftyPS).aestronglyMeasurable
      C B R S hC hB hR hS (by
        intros
        apply integrable)
      (fun j _ ↦ norm_jetLp A j ▸ ha j) fun j hj _ ↦ hfb j hj

theorem composeField_bound :
    HasJetBound (composeField f hf hmp B R hB hR hfb A C S hC hS ha) C $ R*(B*S+2) := by
  intro n
  rw [norm_jetLp]
  apply (composeField.estimate f ..).2
  assumption'
end EulerLpTranslation.SmoothL2Field

-- Merged_OrdinaryWordBounds
namespace EulerOrdinarySobolev
open Fin Finset SmoothL2Field EulerLpFiniteTensor
variable (i)
def axis : Space := single i 1

@[simp] theorem axis_norm : ‖axis i‖ = 1 := by
  unfold axis
  simp

theorem field_ext {A B : SmoothL2Field V} (h : ⇑A = ⇑B) : A = B := by
  cases A
  congr

def wordField (A : SmoothL2Field V) : {n : ℕ} → (Fin n → Fin 3) → SmoothL2Field V
  | 0, _ => A
  | _+1, w => directionalField (wordField A $ tail w) $ axis $ w 0

variable (A B : SmoothL2Field V) {n} (w : Fin n → Fin 3)
@[simp] theorem wordField_zero (w : Fin 0 → _) :
    wordField A w = A := rfl

theorem wordField_field :
    ⇑(wordField A w) = wordDerivative axis A w := by
  induction n
  rfl
  funext
  simp_all [wordField]
  exact .symm $ (A.smooth.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top _) _).iteratedFDeriv_succ_apply_left'

theorem wordField_snoc i :
    wordField A (snoc w i) = wordField (directionalField A $ axis i) w := by
  apply field_ext
  simp [wordField_field]
  exact funext $ wordDerivative_snoc axis _ A.smooth w i

theorem wordField_map {W} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : CLM V W) :
    wordField (mapField L A) w = mapField L (wordField A w) := by
  apply field_ext
  funext
  simp [wordField_field]
  apply wordDerivative_comp_clm
  exact smooth A

theorem wordField_add :
    wordField (addField A B) w = addField (wordField A w) (wordField B w) := by
  apply field_ext
  funext
  simp [wordField_field]
  exact wordDerivative_add axis _ A.smooth B.smooth ..

theorem wordField_toLp_norm_le :
    ‖toLp (wordField A w)‖ ≤ ‖jetLp A n‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [toLp_ae $ wordField A w, jetLp_ae A n] with x _ _
  simpa [*, wordField_field, wordDerivative] using ContinuousMultilinearMap.le_opNorm _ (axis $ w ·)

theorem field_norm :
    norm A.toLp = (eLpNorm A 2 volume).toReal :=
  Lp.norm_toLp ..

theorem jet_norm_le_word_sum n :
    ‖jetLp A n‖ ≤ ∑ w : Fin n → Fin 3, ‖toLp (wordField A w)‖ := by
  simpa [norm_jetLp, field_norm] using (finite_domination volume univ _ (integrable A n).1 (fun w _ ↦ (wordField A w).memLp.norm) $ by
    intro
    simpa [wordField_field, wordDerivative, axis] using multilinear_norm_le_coordinate_sum ..).2

@[simps! field]
def fieldNeg := mapField (-(ContinuousLinearMap.id ℝ V)) A

def fieldSub := addField A $ fieldNeg B

@[simp] theorem fieldSub_field x :
    fieldSub A B x = A x-B x := symm (sub_eq_add_neg ..)


@[simp low] theorem fieldSub_fields :
    ⇑(fieldSub A B) = ⇑A-⇑B := funext $ fieldSub_field A B

theorem word_toLp_eq_orbit (A : SmoothL2Field Space) {n} (w : Fin n → Fin 3) :
    toLp (wordField A w) = wordDerivative axis
      (translation · A.toLp) w 0 := by
  ext1
  filter_upwards [toLp_ae $ wordField A w, iteratedFDeriv_translation_ae A n 0 (axis $ w ·)]
  simp +contextual [wordField_field, wordDerivative]

end EulerOrdinarySobolev


-- Merged_ChildParticleFieldBounds
def EulerSobolevSourceExponent.fixedCost q := 2^q*∑ j ∈ Finset.range (q+1), (j ! : ℝ)^2

namespace EulerChildParticleFieldBounds

structure Data where
  (parentDisplacement parentVelocity parentAcceleration
    displacement velocity acceleration
    childDisplacement childVelocity childAcceleration : SmoothL2Field Space)
  h1 : ∀ x, childDisplacement x = parentDisplacement (x+displacement x)+displacement x
  h2 : ∀ x, childVelocity x = parentVelocity (x+displacement x)+velocity x+
    fderiv ℝ parentDisplacement (x+displacement x) (velocity x)
  h3 : ∀ x, childAcceleration x = parentAcceleration (x+displacement x)+
    fderiv ℝ parentVelocity (x+displacement x) (velocity x)+
    fderiv ℝ parentVelocity (x+displacement x) (velocity x)+
    fderiv ℝ (fderiv ℝ parentDisplacement) (x+displacement x) (velocity x) (velocity x)+
    acceleration x+fderiv ℝ parentDisplacement (x+displacement x) (acceleration x)

abbrev _root_.EulerPhysicalChildFields.CombinedLabelBound (G : Data) q K :=
  ∀ n, let b (F : SmoothL2Field Space) := block direction q (translation · F.toLp) n 0
    b G.childDisplacement+b G.childVelocity+b G.childAcceleration ≤ K^(n+1)*n !^2

end EulerChildParticleFieldBounds
-- Merged_PhysicalGraphGevrey
namespace EulerLpTranslation.SmoothL2Field

open EulerPhysicalL2Scaling

variable {W} [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem norm_jetLp_map_le (L : CLM V W) A n :
    ‖jetLp (mapField L A) n‖ ≤ norm L*‖jetLp A n‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [jetLp_ae (mapField L A) n, jetLp_ae A n] with x hx hy
  exact hx ▸ hy ▸ norm_iteratedFDeriv_comp_left L A.smooth.contDiffAt natCastLeInftyPS

-- Merged_SmoothL2ScalingContinuity
/-! Physical spatial dilation preserves continuity of every actual L²
jet. The proof uses its explicit bounded action on differences. -/

variable (A B : SmoothL2Field V)

def subField := EulerOrdinarySobolev.fieldSub A B

theorem jetLp_subField n :
    jetLp (subField A B) n=jetLp A n-jetLp B n := by
  simp [jetLp, subField, ← MemLp.toLp_sub, iteratedFDeriv_sub
    (A.smooth.of_le natCastLeInftyPS) $ B.smooth.of_le natCastLeInftyPS]

variable (hell : 0 < ell)
def scaleField (A : SmoothL2Field V) : SmoothL2Field V :=
  ⟨scale ell A, by
    have := smooth A
    unfold scale
    fun_prop, fun n ↦ funext (iteratedFDeriv_scale ell _ A.smooth n) ▸ (EulerMeanHarmonic.memLp_dilation _ (integrable A n) _ $ by positivity).const_smul (_ : ℝ)⟩

theorem norm_jetLp_scale_le (hell1 : ell ≤ 1)
    (A : SmoothL2Field V) n :
    ‖jetLp (scaleField ell hell A) n‖ ≤ ell⁻¹^n*‖jetLp A n‖ := by
  simp [norm_jetLp, toReal_eLpNorm (integrable _ n).1]
  erw [funext $ iteratedFDeriv_scale ell _ A.smooth n, ← Pi.smul_def, lpNorm_const_smul]
  gcongr
  simp
  simp_all [abs_of_pos hell]
  apply le_of_sq_le_sq
  rw [EulerMeanHarmonic.lpNorm_dilation_sq]
  apply mul_le_of_le_one_left
  positivity
  bound
  exact (A.smooth.continuous_iteratedFDeriv natCastLeInftyPS).aestronglyMeasurable
  positivity
  simp

end EulerLpTranslation.SmoothL2Field

namespace EulerPhysicalGraphGevrey

open EulerLpTranslation.SmoothL2Field

variable {W} [CompleteSpace V] [NormedAddCommGroup W] [NormedSpace ℝ W] (f : LiftTangent → V) (hperiod : ∀ (c : zmultiples period) z, f (z.1,↑c+z.2)=f z) (hf : ContDiff ℝ ∞ f) (k) (m : Vector3) (C R) (hC : 0 ≤ C) (hR : 0 ≤ R) (hb : JetLpBound f C R) (ell : ℝ) (hell : 0 < ell)

def physicalField (L : CLM V W) :=
  scaleField ell hell $ mapField L ⟨f ∘ graphMap k m, by fun_prop, (graph_Lp_bound f hperiod hf k m C R hC hR hb · |>.1)⟩

end EulerPhysicalGraphGevrey

-- Merged_SmoothTimeAmplitudeScaling
namespace EulerTimeRescaling

/-! Actual smooth coefficient paths and their true time derivatives under
the Euler amplitude/time scaling. The time interval is shortened by the
same positive amplitude used to normalize the initial velocity. -/


variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (ε : ℝ) (he' : 0 < ε) (A : SmoothTimeField (Icc (0 : ℝ) 1) E V)
def coefficient :=
  (compTime A $ timeMap ε he').map $ ε⁻¹ • ContinuousLinearMap.id ℝ V

def derivativeCoefficient :=
  (compTime A $ timeMap ε he').map $ ε⁻¹^2 • ContinuousLinearMap.id ℝ V




end EulerTimeRescaling

end

set_option synthInstance.maxHeartbeats 100000

open EulerPacketCofactor (EndSpace)
open EulerPacketParentLabelBounds EulerPacketParentMeanCoercivity EulerPacketCorrectionCoefficients EulerPacketPressure EulerPacketPrimaryFactorization

noncomputable section

abbrev terminalWordCost {U} [Norm U] δ (ξ : U) :=
  EulerPacketTerminalDatum.wordCost LiftAxis 6 δ*norm ξ

section
open EulerContinuousTimeWeight EulerCylinderSmoothOrbit EulerSourcePotentialCoefficient EulerCylinderLocalSupport EulerSourceNormalResidualBounds EulerFixedEvolutionSobolev EulerCylinderPotential EulerLpCylinderPaths EulerElapsedTimePathGluing EulerCylinderDirichlet.Coefficients EulerSourceCylinderTimeBounds EulerTransverseFixedSobolev EulerCylinderConstantMap ContinuousMap Classical
section
variable {T : ℝ}

-- Merged_PacketFiniteRemainderBounds
abbrev ZeroAngleMean (v : VectorField) :=
  ∀ t x, (∫ θ in 0..period, v (t,x,θ)) = 0

namespace EulerPacketCylinderField

namespace Field

variable {raw} {G : Field T raw} {q d R A}

abbrev UnitProfileBound
    (F : Field T raw) hT {g} hg R d :=
  WordBound (normalized F hT g hg) 6 R 1 d

theorem WordBound.remove_profile hT {g hg}
    (hG : WordBound (normalized G hT g hg) q R A d)
    {C} (hC : 0 ≤ C) (hbound : ∀ t, g t ≤ C) : WordBound G q R (C*A) d := by
  apply (hG.changeProfile 1 _ hC _).of_raw_eq
  all_goals simp_all

theorem WordBound.coarse_grade (hG : WordBound G q R A d) (hR : 1 ≤ R) (hA : 0 ≤ A)
    N p (hN : 1 ≤ N) (hp : p ≤ 2*N+2) (hd : d ≤ 110*(p+1)) :
    WordBound G q (4*R) (A*gradeBase R N^(p+1)) 0 := by
    intro n
    grw [gradeBase, ← pow_mul, ← hd, mul_pow, pow_right_comm, mul_assoc, hG n, majorant_coarse_split R]
    gcongr
    any_goals apply majorant_nonneg
    any_goals bound
    norm_cast
    apply le_trans d.factorial_le_pow
    bound

/-! Uniform estimates for finite coefficient assembly, including zero and terminal grades. -/

variable (M : ℕ) (f : ℕ → VectorField)
theorem wordBound_truncateFamily (G : ∀ i ≤ M, Field T $ f i)  q  R {A : ℕ → ℝ} {d : ℕ → ℕ} (hR : 0 ≤ R) (hA : ∀ i, 0 ≤ A i) (hG : ∀ i hi, WordBound (G i hi) q R (A i) $ d i)  n :
    WordBound (truncateFamily M f G n) q R (A n) $ d n := by
  unfold truncateFamily
  split_ifs
  apply hG
  apply (wordBound_zero q R _).mono_amplitude
  all_goals apply_assumption

variable {M f} in
theorem wordBound_assembleFamily {c} (G : ∀ i ≤ M, Field T $ f i) (H : ∀ i ≤ M, Field T $ c i) {R A} (hR : 1 ≤ R) (hA : 1 ≤ A) (hG : ∀ i hi, WordBound (G i hi) 6 R (2*A^(2*i)) $ highShift i) (hH : ∀ i hi, WordBound (H i hi) 6 R (A^(2*i)) $ highShift i) n :
    WordBound (assembleFamily M f c G H n) 6 R (3*A^(2*n)) $ highShift n := by
  rcases le_trans zero_le_one hR with z
  rcases wordBound_truncateFamily M f G 6 R z (by bound) hG with hg
  cases n
  apply (hg 0).mono_amplitude z
  norm_num
  rename_i n
  apply ((hg _).add $ (wordBound_truncateFamily M c H 6 R z (by bound) hH n).mono_shift hR (by positivity) $ by
    unfold highShift
    omega).mono_amplitude z
  linarith [pow_le_pow_right₀ hA $ mul_le_mul_right (n.le_add_right 1) 2]
/-! Removing the literal leading coefficient before bounding the packet remainder. -/

open Finset

def select test [Decidable test] {f g}
    (F : Field T f) (G : Field T g) : Field T fun z ↦ if test then f z else g z :=
  if h : test then congr F $ by simp_all else congr G $ by simp_all

def evaluateRemainder M (hM : 1 ≤ M) κ (f : ℕ → VectorField)
    (G : ∀ i, Field T $ f i) : Field T $ fieldSum M κ f-κ • f 1 :=
  (evaluateFamily M κ _ fun i ↦ select (i=1) (.zero T) $ G i).congr $ by
    simp [fieldSum, evaluate, sum_ite, filter_ne', mem_range_succ_iff.2 hM]

end Field

-- Merged_PacketKnownPieceScales
variable {K} [TopologicalSpace K]
theorem smul_profile_pos {g : ContinuousMap K ℝ} (hg : ∀ t, 0 < g t) {c : ℝ} (hc : 0 < c)  t :
    0 < (c • g) t := by simp_all

namespace KnownPiece

def shift (k : KnownPiece) i :=
  match k with
  | .high => highShift i
  | .mean => meanShift i
  | .corrector => highShift $ i-1

variable (k : KnownPiece) (S : Scales K) (i : ℕ)
def profile :=
  match k with
  | .high => S.high i
  | .mean => S.mean i
  | .corrector => S.high $ i-1

theorem profile_pos t :
    0 < profile k S i t := by
  cases k
  all_goals apply_rules [S.high_pos, S.mean_pos]

end KnownPiece

-- Merged_PacketKnownTermScales
end EulerPacketCylinderField

-- Merged_PacketMeanGradeBounds
/-! The actual mean solver closes a grade at its constant source profile.
Only fixed source costs are absorbed into the radius; the grade amplitude
cancels without any loss. -/
namespace EulerMeanPacketProvider.Budget
def enlargeRadius {D q R} (M : Budget D q R) R' (h : R ≤ R') : Budget D q R' :=
  { M with
    radius_budget := le_trans M.radius_budget h
    acceleration_budget := le_trans M.acceleration_budget h
    continuous_acceleration_budget := le_trans M.continuous_acceleration_budget h }

variable {D R} (L : Budget D 6 R)

/-- The mean source costs are fixed before selecting any grade or its profile. -/
structure GradeGuards : Prop where
  velocity : velocityCost L ≤ R
  derivative : derivativeCost L ≤ R
  pressureGradient : pressureGradientCost L ≤ R

end EulerMeanPacketProvider.Budget

abbrev InitialHistory (D : Data U) {τ} hτ (htauT : τ < D.T) :=
  HistoryData $ D.initial hτ htauT.le

section
variable [CompleteSpace U] {D : Data U}
-- Merged_TransversePacketJoinedBounds

open HistoryData
namespace EulerTransversePacketProvider
theorem standard_norm_TransversePacketJoinedBounds : ∀ i, ‖standardDirection i‖ ≤ 1 :=
  by simp [EulerMetricHeatEnergy.standardDirection_norm]
section
omit [CompleteSpace U]
variable {v v_t} (V : Field D.T v) (Vt : Field D.T v_t)

theorem slowPotOrbit : CylinderOrbitSmooth (potentialPath D.potentialCoefficientPath V.path) :=
  potentialPath_orbit D.potentialCoefficientPath_orbit V.orbit

theorem slowPotTimeOrbit : CylinderOrbitSmooth (potentialDerivative _ D.potentialCoefficientPath D.potentialDerivative V.path Vt.path) :=
  (potentialPath_orbit D.potentialDerivative_orbit V.orbit).add $ slowPotOrbit Vt

open EulerLpOperatorField in
def slowCorrectorField (hm : ZeroAngleMean v) : Field D.T (D.curlCorrector v) where
  path := path D.FInv.field $ potentialPath D.potentialCoefficientPath V.path
  orbit := path_orbit _ D.FInv.translation_contDiff _ $ slowPotOrbit V
  raw_eq t x θ := by
    rcases slowPotOrbit V with o
    have := smoothField_continuous _ $ fieldFDeriv_smooth _ $ pointField_smooth o t
    rw [Data.curlCorrector, pf_eq (f := fun x ↦ curlOperator $ fieldFDeriv (pointField o t) x ∘L inl ℝ Space ℝ ∘L D.FInv t x.1) (by fun_prop) $ by
      grw [path, ContinuousMap.sum_apply, Lp.coeFn_fun_finsetSum]
      filter_upwards [ae_all_iff.2 fun i ↦ (fullOperatorMap_ae (curlCoefficientPath i D.FInv.field t) $ derivativePath _ i.succ t).and $ pointField_ae (derivativePath_orbit _ o i.succ) t] with x ht
      rw [curlOperator_apply, curlMatrix_coordinates]
      congr! 2
      rw [← pointField_derivativePath _, ← (ht _).2]
      exact (ht _).1]
    beta_reduce
    rw [← coverField_fderiv (z := (x,θ)), curlOperator_apply]
    rcases pointField_continuous V.orbit t with C
    congr! 4
    all_goals simp [Data.rawPotential, V.raw_eq, fieldLift, pf_eq (hp := o) (by
      unfold integralField coveringMap
      fun_prop) $ (full_ae ..).trans $ (integralField_ae id continuous_id _ _ C $ pointField_ae ..).mono fun x ↦ congrArg _, primitiveField_cover _ C $ by simpa [V.raw_eq] using hm t, potentialCoefficient_apply]
    rw [EulerAngleMeanZeroPrimitive.primitive_map]
    rfl
    fun_prop

def slowCorrectorDerivativeField :=
  Field.clamped (hT := D.T_nn) _ $
    derivative_orbit _ _ _ D.FInv.translation_contDiff D.inverseDerivative_orbit _ _
      (slowPotOrbit V) $ slowPotTimeOrbit V Vt

theorem slowCorrectorField_time hm (ht : TimeDerivative D.T_nn V Vt) :
    TimeDerivative D.T_nn (slowCorrectorField V hm) (slowCorrectorDerivativeField V Vt) := fun t ↦
  (HasDerivWithinAt.fun_sum (u := .univ) fun i _ ↦ fullProduct_hasDerivWithinAt _ _ (curlCoefficientPath i _) (curlCoefficientPath i _)
      ((curlCoefficient i).hasFDerivAt.comp_hasDerivWithinAt _ $ D.inverse_hasDerivWithinAt · · ·) (derivativePath _ i.succ) (derivativePath _ i.succ)
      (fun t ↦ by
        rcases slowPotTimeOrbit V Vt with p
        rcases slowPotOrbit V with o
        convert (valueOperator 0 ∘L wordAtLevel 0 1 (fun _ ↦ i.succ) le_rfl).hasFDerivAt.comp_hasDerivWithinAt _ $ sobolevPath_hasDerivWithinAt o p (fullProduct_hasDerivWithinAt _ _ _ _ (fun t ht x ↦ by
      rcases D.normal_hasDerivWithinAt t ht x with hm
      convert (hm.norm_sq.inv $ pow_ne_zero 2 $ norm_ne_zero_iff.2 $ normal_ne_zero _ x).neg.smul (crossOperator.hasFDerivAt.comp_hasDerivWithinAt t hm) using 2
      simp [potentialCoefficient_apply, potentialMultiplier, extendPath]
      apply (normalTimeMap_potential _ _ _ (normal_ne_zero _ x) fun _ ↦ normalFunctional_apply ..).trans
      simp [potentialMultiplierDerivative, extendPath]
      module) _ _ (primitive.hasFDerivAt.comp_hasDerivWithinAt _ $ ht ·)) 1 t using 1
        funext r
        all_goals exact (path_word_evaluation ‹_› ..).symm.trans (wordAtLevel_value 0 1 _ le_rfl $ sobolevPath _ _ ‹_› _).symm) t).congr_deriv Finset.sum_add_distrib

/-- A Gevrey bound on the directional blocks of an orbit at the origin. -/
abbrev OrbitBound {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    q (u : LiftTangent → E) R A d :=
  ∀ n, block standardDirection q u n 0 ≤ A*majorant R d n

abbrev NormalizedBound {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] q
    {g : IccPath T ℝ} (hg : ∀ t, 0 < g t) (u : IccPath T $ CylinderL2 V) R A d :=
  OrbitBound q (pathTranslate · (normalize g hg u)) R A d

abbrev ResponseBound q
    {g : IccPath T ℝ} (hg : ∀ t, 0 < g t) (u : IccPath T LiftL2 × IccPath T LiftL2)
    R A d := NormalizedBound q hg u.1 R A d ∧ NormalizedBound q hg u.2 R A d

theorem pair_amplitude_bounds
    (S : ∀ {r}, Forcing D r → InitialData D → IccPath D.T LiftL2 × IccPath D.T LiftL2)
    (hs : ∀ {r} (G : Forcing D r) I, CylinderOrbitSmooth (S G I).1 ∧ CylinderOrbitSmooth (S G I).2)
    (hm : ∀ {r r'} (G : Forcing D r) (H : Forcing D r') I J (a : ℝ),
      H.path = a • G.path → J.value = a • I.value → S H J = a • S G I)
    {g : IccPath D.T ℝ} {hg : ∀ t, 0 < g t} {q R C d e}
    (hunit : ∀ {r} (G : Forcing D r) I, NormalizedBound q hg (forcingPath G) R 1 d →
      OrbitBound q (translate · (I.value : CylinderL2 U)) R 1 d → ResponseBound q hg (S G I) R C e)
    {r} (G : Forcing D r) I {A} (hA : 0 ≤ A)
    (hb : NormalizedBound q hg (forcingPath G) R A d)
    (hi : OrbitBound q (translate · (I.value : CylinderL2 U)) R A d) :
    ResponseBound q hg (S G I) R (C*A) e := by
  rcases hA.eq_or_lt with rfl | hA'
  rw [hm G G I I 0]
  simp [ResponseBound, NormalizedBound, OrbitBound]
  simpa [hg, ne_of_gt, forcingPath, includePath, DFunLike.ext_iff] using (hb 0).trans' $ (block_zero ..).trans_ge $ norm_le_baseSize ..
  simpa using (hi 0).trans' $ (block_zero ..).trans_ge $ norm_le_baseSize ..
  let F := G.forcingField.smul A⁻¹
  let H : Forcing D _ := ⟨A⁻¹ • G.path, F.orbit, F.raw_eq, by simp [G.mean_zero]⟩
  let J : InitialData D := ⟨A⁻¹ • I.value, by simpa using I.orbit.const_smul _, by simp [I.mean_zero]⟩
  apply (hunit H J ..).imp
  iterate 2
    intro h n
    apply le_of_le_of_eq $ block_restore_bound _ hA _ n 0 (h n)
    ring
    apply normalize_orbit_contDiff
    simp [hs]
    simp [hm G H I J _ rfl rfl, ne_of_gt hA']
  all_goals
    intro
    simp [H, J, forcingPath, -one_mul]
    apply block_normalize_bound _ _ _ _ _ hA'
    simp
    apply_assumption
  apply normalize_orbit_contDiff
  exact G.path_orbit
  exact I.orbit

end
end EulerTransversePacketProvider
namespace EulerTransversePacketJoin
variable {q}
def Budget.enlargeRadius {τ hTau htT B q} (L : Budget D τ hTau htT B ι q) R' (h : R L ≤ R') :=
  { L with
    R := R'
    history_weak := le_trans L.history_weak h
    history_strong := le_trans L.history_strong h
    history_uniform := le_trans L.history_uniform h
    forcing_radius := le_trans L.forcing_radius h
    forward_radius := le_trans L.forward_radius h }

def NormalBudget.enlargeRadius {R} (N : NormalBudget D q R) R' (h : R ≤ R') :
    NormalBudget D q R' := { N with radius := le_trans N.radius h }
variable {τ} {hTau : 0 < τ} {htT} (B : InitialHistory D hTau htT) {raw} (G : Forcing D raw)

def highSolve (raw : VectorField) : VectorField × ScalarField :=
  if h : Nonempty $ Forcing D raw then
    let W := wave htT B $ choice h
    (W.vector, W.scalar)
  else (0,0)

theorem highSolve_eq : highSolve B raw =
    ((wave htT B G).vector,(wave htT B G).scalar) := by
  rw [highSolve, dite_eq_left ⟨G⟩]
  generalize choice _ = H
  have := congrArg (projectPath D.support_measurable) $ G.forcingField.path_eq_of_same_raw H.forcingField
  cases G
  simp_all [Forcing.forcingField,project_include]
  aesop

end EulerTransversePacketJoin
section
omit [CompleteSpace U]
variable {q R} (N : NormalBudget D q R)
abbrev wavePressure f v :=
  period*pressureCost LiftAxis q N.Ri N.C N.C f v

theorem wavePressure_nonneg {f v}
    (hf : 0 ≤ f) (hv : 0 ≤ v) : 0 ≤ wavePressure N f v := by
  unfold wavePressure pressureCost sobolevCoefficientAmplitude sobolevCoefficientRadius period
  positivity [N.Ri_nonneg, N.C_nonneg]

structure WaveGuards (C R A B pressure : ℝ) : Prop where
  data_nonneg : 0 ≤ C
  common : A*C ≤ R
  correctorTime : 108*B^2*(period*A)*C ≤ R
  pressureGradient : 3*pressure*C ≤ R

variable {v vt} (V : Field D.T v) (Vt : Field D.T vt)
    (hm : ZeroAngleMean v) {p : ScalarField} {Q : IccPath D.T (CylinderL2 ℝ)}
    (hq : ContDiff ℝ ∞ (pathTranslate · Q))
    (he : ∀ (t : EvolutionInterval D.T) x θ, p (t,x,θ) = scalarPointField Q hq t (x,θ))

structure WaveGrades
    {g : IccPath D.T ℝ} (hg : ∀ t, 0 < g t) (R e) : Prop where
  velocity : V.UnitProfileBound D.T_nn hg R e
  derivative : Vt.UnitProfileBound D.T_nn hg R e
  corrector : (slowCorrectorField V hm).UnitProfileBound D.T_nn hg R e
  correctorDerivative : (slowCorrectorDerivativeField V Vt).UnitProfileBound D.T_nn hg R e
  pressure : (scalarGradientField p Q hq he).UnitProfileBound D.T_nn hg R e
  angular : (angularGradientField hq he D.m₀).UnitProfileBound D.T_nn hg R e

variable {hq} in
open Finset NormalBudget in
/-- The pressure and corrector estimates depend on the normalized response,
regardless of how the transverse solve treats the history interval. -/
theorem EulerPacketCylinderField.waveGradeBounds {R} (N : NormalBudget D 6 R)
    {g hg c C F A0 df d e} (hc : 0 < c) (hR : 1 ≤ R) (hF0 : 0 ≤ F) (hA0 : 0 ≤ A0)
    (W : WaveGuards C R A0 N.blockAmplitude (wavePressure N F A0))
    (hdf : df ≤ d) (hde : d+2 ≤ e)
    {f : IccPath D.T LiftL2} (hf : ContDiff ℝ ∞ (pathTranslate · f))
    (hF : NormalizedBound 6 hg f R (F*(c*C)) df)
    (hv : (V.normalized D.T_nn g hg).WordBound 6 R (A0*(c*C)) d)
    (ht : (Vt.normalized D.T_nn g hg).WordBound 6 R (A0*(c*C)) d)
    (hp : Q = sourcePressure D.M _ _ D.normalLower_pos D.normal_lower f V.path) :
    WaveGrades V Vt hm hq he (smul_profile_pos hg hc) R e := by
  rcases W with ⟨_, a, b, w⟩
  rcases normalize_orbit_contDiff hg V.orbit with o
  rcases period_pos.out.le with hP
  have sd {L i} (hL : norm L ≤ 1 := by simp [gradientComponent, basisVector, D.m₀_unit]) : NormalizedBound 6 hg (derivativePath (pathMap L Q) i) R (wavePressure N F A0*(c*C)) $ d+1 := by
    rcases normalize_orbit_contDiff hg hq with hW
    erw [NormalizedBound, ← derivativePath_weight _ _ $ pathMap_orbit_contDiff L Q hq,
      ← show pathMap L (normalize g hg Q) = weight _ (pathMap L Q) by ext1; exact (map L).map_smul ..]
    refine derivativePath_majorant _ (pathMap_orbit_contDiff L _ hW) i 6 R _ d fun n ↦ le_trans (pathMap_translation L (normalize g hg Q) ▸ block_comp_le hW $ EulerCompactPath.norm_compLeftContinuous_le.trans $ L.norm_compLpL_le.trans hL) ?_
    rw [one_mul]
    rcases N.Rc_nonneg with hr
    choose hi hb using inverseRadius_bounds D.normalLower_pos hr N.inverse_radius
    rcases product_orbit_contDiff _ D.M.translation_contDiff o with hw
    rcases normalize_orbit_contDiff hg hf with hf'
    have := N.C_nonneg
    have pr : sobolevCoefficientRadius _ (4*N.Ri) ≤ R := N.radius.trans' $ by
      unfold sobolevCoefficientRadius Data.correctorCoefficientRadius
      gcongr
      linarith
    erw [hp, ← sourcePressure_weight, show wavePressure N F A0*(c*C) = wavePressure N (F*(c*C)) (A0*(c*C)) by
        unfold wavePressure pressureCost
        ring, mul_assoc, ← funext $ pathPrimitive_translation _]
    refine le_trans (block_comp_clm_le (sourceResidual_contDiff (M := D.M) (m := D.normal) (hcm := D.normalLower_pos) (hm := D.normal_lower) hf' o) n 0) $ mul_le_mul pathPrimitive_norm (product_orbit_block_bound (normalFunctional_translation_contDiff ..) standard_norm_TransversePacketJoinedBounds (by simpa using hf'.sub $ hw.const_smul 2) ?_ ?_ (by
      unfold sobolevCoefficientAmplitude sobolevCoefficientRadius
      positivity) pr (EulerSourceForwardCoefficient.sourceForcing_translation_bound _ _ hr this N.inverse_radius (SmoothCoefficientPath.map_derivative_bound _ (LinearIsometry.norm_toContinuousLinearMap_le _) $ N.normal_bound ·)) (fun j ↦ by
      simp
      apply le_trans (block_sub_le hf' (hw.const_smul 2) j 0)
      grw [block_smul_le hw, hF, majorant_mono_shift _ hR _ _ j hdf, product_orbit_block_bound D.M.translation_contDiff standard_norm_TransversePacketJoinedBounds o ?_ this ?_ pr (fun j a ↦ by grw [tb hr this N.strain_bound, majorant_radius_mono _ _ hr hb]) hv, abs_two]
      linarith
      all_goals positivity) n) (block_nonneg ..) hP
    all_goals positivity
  have absorb {raw a i hT hb} {F : Field _ raw}
      (h : (F.normalized hT g hg).WordBound 6 R (a*(c*C)) i)
      (har : a*C ≤ R) (hij : i+1 ≤ e := by omega) (ha : 0 ≤ a := by positivity) :=
    (h.changeProfile (c • g) hb (C := c⁻¹) (by positivity) $ by simp [hc.ne']).absorb_amplitude_to hR (by positivity) (by field_simp; assumption) hij
  have := wavePressure_nonneg N hF0 hA0
  choose h0 h1 i1 i2 i3 i4 using N.coefficient_bounds
  rcases normalize_orbit_contDiff hg Vt.orbit with ot
  rcases D.FInv.translation_contDiff with fi
  have pot {X} {p : IccPath D.T _} hX hp i (hbp : OrbitBound 6 (pathTranslate · p) R (A0*(c*C)) d) : OrbitBound 6 (pathTranslate · $ potentialPath X p) R _ d :=
    product_orbit_block_bound hX standard_norm_TransversePacketJoinedBounds (pathPrimitive_orbit_contDiff p hp) (D := period*(A0*(c*C))) h0 h1 (by positivity) N.radius i fun j ↦ by
      simpa [Function.comp_def, pathPrimitive_translation, mul_assoc] using le_trans (block_comp_clm_le hp j 0) $ mul_le_mul pathPrimitive_norm (hbp j) (block_nonneg ..) hP
  have curl {X p s n} {c : ℝ} hX hp (i : ∀ n a, _) h (b : 0 ≤ c := by positivity [N.blockAmplitude_nonneg]) : block standardDirection 6 (pathTranslate · $ normalize g hg $ path X p) n 0 ≤ _ :=
    have hn := normalize_orbit_contDiff hg (p := p) hp
    by simpa [path, ← sum_fn, term, EulerContinuousTimeWeight.normalize, derivativePath_weight _ p hp, fullMultiplier_weight] using le_trans (block_finset_sum_le (s := .univ) (fun k _ ↦ product_orbit_contDiff _ (curlCoefficientPath_orbit k X hX) $ derivativePath_orbit _ hn k.succ) n 0) $ sum_le_sum fun k _ ↦ product_orbit_block_bound (curlCoefficientPath_orbit k X hX) standard_norm_TransversePacketJoinedBounds (derivativePath_orbit _ hn _) h0 h1 b N.radius (fun j a ↦ le_trans (mapCoefficientPath_bound (opNorm_le_bound _ zero_le_one fun B ↦ by simpa [curlCoefficient] using le_trans (crossLeft_norm_le _) $ B.adjoint.le_opNorm $ .single k 1) hX j a) $ i j a) (derivativePath_majorant _ hn _ 6 R c s h) n
  rcases potentialPath_weight _ V.path _ ▸ pot D.potentialCoefficientPath_orbit o i3 hv with hp
  refine ⟨absorb hv a, absorb ht a,
    absorb (fun n ↦
      le_trans (curl fi (slowPotOrbit V) i1 hp) $ by
        unfold blockAmplitude majorant
        ring_nf
        bound) b hde,
    absorb (fun n ↦ by
      simp [slowCorrectorDerivativeField, Field.clamped, EulerCylinderSlowCurl.derivative]
      apply le_trans (block_add_le (normalize_orbit_contDiff hg $ path_orbit _ D.inverseDerivative_orbit _ $ slowPotOrbit V)
        (normalize_orbit_contDiff hg $ path_orbit _ fi _ $ slowPotTimeOrbit V Vt) n 0)
      grw [curl D.inverseDerivative_orbit (slowPotOrbit V) i2 hp,
        curl fi (slowPotTimeOrbit V Vt) i1 fun j ↦ by
          simpa [potentialDerivative, EulerContinuousTimeWeight.normalize, potentialPath_weight, Pi.add_def, ← add_mul] using le_trans (block_add_le (potentialPath_orbit D.potentialDerivative_orbit o)
            (potentialPath_orbit D.potentialCoefficientPath_orbit ot) j 0) $
            add_le_add (pot D.potentialDerivative_orbit o i4 hv j) $
              pot D.potentialCoefficientPath_orbit ot i3 ht j]
      unfold blockAmplitude majorant
      ring_nf
      bound) b hde,
    absorb (fun n ↦ by
      simp [scalarGradientField, Field.finsetSum, Field.congr, Field.ofLifted, ← sum_fn]
      exact le_trans (block_finset_sum_le (fun i _ ↦ normalize_orbit_contDiff hg $ Field.orbit _) ..) $ le_of_le_of_eq (sum_le_sum fun i _ ↦ (sd) n) $ by
        simp
        ring) w,
    absorb sd $ by nlinarith [w]⟩

end

namespace EulerTransversePacketJoin.Budget
variable {τ hTau htT B q} (L : Budget D τ hTau htT B LiftAxis q) (N : NormalBudget D q L.R)

def pressureAmplitude := wavePressure N 1 L.commonCost

/-- Both history solves use the same translated frame and curvature bounds. -/
def historyJetBounds :=
  let I := D.initial hTau htT.le
  PProd.mk (tb L.Rc_nonneg L.C₀_nonneg fun n ↦ I.frame_spatial_bound n fun _ ↦ L.frame_bound n _) $
    PProd.mk (tb L.Rc_nonneg L.C₁_nonneg fun n ↦ I.frameDerivative_spatial_bound n fun _ ↦ L.frameDerivative_bound n _) $
      tb L.Rc_nonneg L.CH_nonneg L.hessian_bound


abbrev historyProduct (K : type_of% (D.initial hTau htT.le).frame)
    {p} hp {C A} hC hA :=
  product_orbit_block_bound (q := q) K.translation_contDiff
    standard_norm_TransversePacketJoinedBounds (u := p) hp (C := C) (D := A)
    L.Rc_nonneg hC hA L.radius_bounds.2

variable {raw} (G : Forcing D raw) (d)

/-- The normalized glued path splits into the history part and the normalized forward part. -/
theorem joinBlock ⦃u : VectorCylinderTimePath τ⦄ ⦃v⦄ (hm : u ⟨τ,hTau.le,le_rfl⟩ = v ⟨0,le_rfl,by linarith⟩)
    (hu : CylinderOrbitSmooth u) (hv : CylinderOrbitSmooth v) n :
    block standardDirection q (pathTranslate · $ normalize _ L.fullProfile_pos $ join hTau.le htT.le u v) n 0 ≤
      block standardDirection q (pathTranslate · u) n 0+block standardDirection q (pathTranslate · $ normalize _ L.positive v) n 0 := by
  rcases normalize_orbit_contDiff L.fullProfile_pos $ join_orbit_contDiff hTau.le htT.le u v hu hv with hf
  simp [block_eq_sum_levels, hf, hu, normalize_orbit_contDiff, hv, wordSum, ← Finset.sum_add_distrib]
  gcongr
  apply (norm_le _ $ by positivity).2
  rintro ⟨t,h0,h1⟩
  rw [← evalCLM_apply ℝ, ← wordDerivative_comp_clm _ hf, Function.comp_def]
  rcases le_total t τ with ht | ht
  simp [fullProfile, profile, join_left (t := ⟨t,h0,ht⟩)]
  erw [wordDerivative_comp_clm (evalCLM ℝ _) hu]
  swap
  simp [fullProfile, profile, join, repairJoin, projIcc_of_right_le, projIcc_of_mem, hm, L.initial_one, ht, h1, -map_smul]
  erw [wordDerivative_comp_clm (evalCLM ℝ _) $ normalize_orbit_contDiff L.positive hv]
  all_goals exact le_trans (norm_coe_le_norm _ _) $ by simp

theorem unit (hforce : NormalizedBound q L.fullProfile_pos (forcingPath G) L.R 1 d) :
    ResponseBound q L.fullProfile_pos (wave htT B G).paths L.R L.commonCost (d+3) := by
  refine forall_and.mp fun n ↦ ?_
  cases L.radius_bounds
  cases L.cost_nonneg
  rename_i r1 r2 c0 c1
  let F := normalize _ L.fullProfile_pos $ forcingPath G
  let Gi := G.initial hTau htT.le
  let Gt := G.tail hTau.le htT
  have tc {S} (φ : C(EvolutionInterval S, _)) j :
      block standardDirection q (pathTranslate · (F.comp φ)) j 0 ≤ _ :=
    le_trans (block_le_of (normalize_orbit_contDiff _ G.path_orbit) (compCLM ℝ _ φ)
      fun p ↦ (BoundedContinuousFunction.mkOfCompact p).norm_compContinuous_le φ) (hforce j)
  have h1 j := (show F.comp (initialInclusion htT.le) = forcingPath Gi by ext1; simp [F, initialInclusion, fullProfile, profile, join_left]; rfl) ▸ tc _ j
  rcases historyJetBounds L with ⟨K0, K1, K2⟩
  rcases historyProduct L with P
  rcases joinBlock L with J
  cases L
  rename_i gp gi _ nm no ss nh _ _ _ _ _ _ R a b c e f hl fb fdb hb hw hs hu fi fr fwr pr
  have h2 j := le_trans ((show F.comp (tailInclusion _ hTau.le) = normalize _ gp (forcingPath Gt) by
    ext1 ⟨t,h⟩
    unfold F fullProfile profile join
    simp [tailInclusion, repairJoin, projIcc_of_mem, *]
    rfl) ▸ tc _ j) $ mul_le_mul_of_nonneg_left (majorant_mono_shift _ r1 _ (d+2) j le_self_add) zero_le_one
  have := majorant_nonneg R (by linarith) (d+3) n
  rcases traceCost_nonneg τ hTau.le with ht
  let Id := D.initial hTau htT.le
  refine (fun hQ hQ1 hH hG ↦ ?_) Id.frame.translation_contDiff Id.frameDerivative.translation_contDiff B.H.translation_contDiff Gi.path_orbit
  rcases B.coefficients.continuousVelocity_block_bound _ standard_norm_TransversePacketJoinedBounds q hQ hQ1 hH a b c e zero_le_one K0 K1 K2 hw hs hl _ hG _ h1 with cv
  rcases B.coefficients.translatedPaths_contDiff hQ hQ1 hH _ hG with ⟨hv, ha, -⟩
  have cw k := le_trans (cv k 0) $ mul_le_mul_of_nonneg_left (majorant_mono_shift R r1 _ (d+3) k $ by omega) ht
  have h3 n := le_trans (trace_block_le q hv ⟨_, hTau.le, le_rfl⟩ n 0) $ cv n 0
  open Wave in exact (fun X Y ↦ ⟨le_trans (le_trans (J (match_v _) (past_orbit _) (Forcing.velocityPath_orbit ..) n) $ add_le_add (P _ hv b ht K0 cw n) $ Gt.source_velocity_normalized_bound (I := forwardInitial ..) standard_norm_TransversePacketJoinedBounds nm no ss nh gi f ht zero_le_one a b c fi X Y fr fwr pr h2 h3 r2 n) $ by
    unfold commonCost velocityCost
    nlinarith, le_trans (le_trans (J (match_d _) (pastD_orbit _) (Forcing.derivativePath_orbit ..) n) $ add_le_add (le_trans (block_add_le (product_orbit_contDiff _ hQ1 hv) (product_orbit_contDiff _ hQ ha) n 0) $ add_le_add (P _ hv c ht K1 cw n) $ P _ ha b zero_le_one K0 (by simpa using (B.coefficients.accelerationPath_block_bound _ standard_norm_TransversePacketJoinedBounds q hQ hQ1 hH a b c e zero_le_one K0 K1 K2 hw hs hl hu hG _ h1 · 0)) n) $ Gt.source_derivative_normalized_bound (I := forwardInitial ..) standard_norm_TransversePacketJoinedBounds nm no ss nh gi f ht zero_le_one a b c fi X Y fr fwr pr h2 h3 r1 n) $ by
    unfold commonCost derivativeCost
    nlinarith⟩) (fun j t ↦ fb j _) fun j t ↦ fdb j _

abbrev GradeGuards (L : Budget D τ hTau htT B LiftAxis 6) (N : NormalBudget D 6 L.R) :=
  WaveGuards 1 L.R L.commonCost N.blockAmplitude (L.pressureAmplitude N)

end EulerTransversePacketJoin.Budget

-- Merged_PacketCommonRadius
end

namespace EulerPacketCommonRadius


/-- Radius needed by the mean and coefficient parts, before adding the transverse costs. -/
def baseRadius {Tc Rm O DM} {C : CoefficientData period Tc O}
    (M : EulerMeanPacketProvider.Budget DM 6 Rm) (CB : CoefficientBudget C) R :=
  Rm+R+CB.termCost+sobolevCoefficientRadius LiftAxis CB.Rc+
    M.velocityCost+M.derivativeCost+M.pressureGradientCost

variable {Tc O} {C : CoefficientData period Tc O}
  {DM Rm} (M : EulerMeanPacketProvider.Budget DM 6 Rm)
  [CompleteSpace U]
  {D : Data U} {τ hTau htT}
  {B} (L : Budget D τ hTau htT B LiftAxis 6)
  (N : NormalBudget D 6 L.R) (CB : CoefficientBudget C)

def commonRadius :=
  baseRadius M CB L.R+L.commonCost+135*N.blockAmplitude^2*(period*L.commonCost)+
    3*L.pressureAmplitude N

theorem commonRadius_bounds :
    let r := commonRadius M L N CB
    L.R ≤ r ∧
    Rm ≤ r ∧
    CB.termCost ≤ r ∧
    sobolevCoefficientRadius LiftAxis CB.Rc ≤ r ∧
    M.velocityCost ≤ r ∧
    M.derivativeCost ≤ r ∧
    M.pressureGradientCost ≤ r ∧
    L.commonCost ≤ r ∧
    108*N.blockAmplitude^2*(period*L.commonCost) ≤ r ∧
    3*L.pressureAmplitude N ≤ r := by
  rcases L.commonCost_nonneg with h0
  unfold commonRadius baseRadius Budget.pressureAmplitude
  and_intros
  all_goals linarith [M.costs_nonneg, M.radius_bounds, L.radius_bounds, CB.termCost_nonneg, wavePressure_nonneg N zero_le_one h0,
    sobolevCoefficientRadius_nonneg (ι := LiftAxis) _ CB.Rc_nonneg,
    mul_nonneg (sq_nonneg N.blockAmplitude) $ mul_nonneg period_pos.out.le h0]

end EulerPacketCommonRadius

-- Merged_PacketProfileCoarseBounds
/-! Removing the bounded time profile and performing the one final coarse factorial split. -/

namespace EulerPacketTimeProfile.Scales
variable {K} [TopologicalSpace K] (S : Scales K) (p)

theorem mean_le_coarse  t : S.mean p t ≤ S.H0^(2*p) :=
  pow_le_pow_right₀ S.H0_one_le $ by omega

theorem high_le_coarse (hp : 1 ≤ p)  t : S.high p t ≤ S.H0^(2*p) := by
  have := S.H0_one_le
  grw [high_apply, highScale, meanScale, S.growth_le, ← pow_succ']
  gcongr
  omega

end EulerPacketTimeProfile.Scales

-- Merged_PacketProfileRegularity
namespace EulerPacketCylinderField
open EulerMeanPacketProvider Finset
abbrev JointEven {V : Type*} T (f : Domain → V) :=
  ∀ (t : EvolutionInterval T) x θ, f (t,-x,-θ) = f (t,x,θ)

structure CoefficientEven (T) (O : Operators) : Prop where
  inverse : JointEven T O.inverseFrame
  strain : JointEven T O.strain
  normal : JointEven T O.normal

variable {O : Operators} {p : ℕ} {a : ℕ → Profile} (M : Data) [CompleteSpace U] (D : Data U)

structure ProfileParity (T) (a : Profile) : Prop where
  high : JointOdd T a.high
  mean : JointOdd T a.mean
  corrector : JointOdd T a.corrector
  pressure : JointOdd T $ pressureGradient a.highPressure

def tailGrades N := Finset.Ico (N+1) $ 2*N+3

def Field.changeTime {raw T'} (G : Field T raw) (h : T = T') :
    Field T' raw := h ▸ G

def homogeneousForcing :=
  EulerTransversePacketPrimary.zeroForcing D

theorem Field.changeTime_derivative {raw raw_t T'}
    {G : Field T raw} {H : Field T raw_t} (h : T = T') {hT hT'}
    (hd : TimeDerivative hT G H) :
    TimeDerivative hT' (changeTime G h) (changeTime H h) := by aesop

def rawTimeDerivative (T : ℝ) (raw : VectorField) : VectorField := fun z ↦
  derivWithin (fun t ↦ raw (t,z.2)) (EvolutionInterval T) z.1

def Field.actualTimeDerivative {v w} {V : Field T v} {W : Field T w}
    (hT : 0 < T) (h : TimeDerivative hT.le V W) : Field T (rawTimeDerivative T v) :=
  congr W fun t _ _ ↦ (raw_hasDerivWithinAt h ..).derivWithin $ uniqueDiffOn_Icc hT _ t.2

structure ProfileRegularity (T hT)
    (S : Set Space) (a : Profile) where
  high : Field T a.high
  mean : Field T a.mean
  corrector : Field T a.corrector
  pressure : Field T $ pressureGradient a.highPressure
  highDerivative : Field T (rawTimeDerivative T a.high)
  meanDerivative : Field T (rawTimeDerivative T a.mean)
  correctorDerivative : Field T (rawTimeDerivative T a.corrector)
  high_time : TimeDerivative hT high highDerivative
  mean_time : TimeDerivative hT mean meanDerivative
  corrector_time : TimeDerivative hT corrector correctorDerivative
  high_zero : ∀ (t : EvolutionInterval T) x, x ∉ S → ∀ θ, a.high (t,x,θ) = 0
  corrector_zero : ∀ (t : EvolutionInterval T) x, x ∉ S → ∀ θ, a.corrector (t,x,θ) = 0
  pressure_zero : ∀ (t : EvolutionInterval T) x, x ∉ S → ∀ θ,
    pressureGradient a.highPressure (t,x,θ) = 0
  mean_angle : ∀ (t : EvolutionInterval T) x θ, a.mean (t,x,θ) = a.mean (t,x,0)
  highPressure_smooth : ∀ t, ContDiff ℝ ∞ (a.highPressure ⟨t,·⟩)
  meanPressure_smooth : ∀ t, ContDiff ℝ ∞ (a.meanPressure ⟨t,·⟩)
  meanPressure_angle : ∀ t x θ, (pressureJet a.meanPressure (t,x,θ)).2 angleDirection = 0

abbrev SourceProfile S :=
  ProfileRegularity M.T M.T_nn S

namespace ProfileRegularity

variable {hT S}

def zero T hT S :
    ProfileRegularity T hT S 0 := by
  refine' let Z := Field.zero T
    let Zt := Z.congr (raw' := rawTimeDerivative T 0) _
    ⟨Z, Z, Z, Z.congr _, Zt, Zt, Zt, _, _, _, _, _, _, _, _, _, _⟩ <;> first | intro; apply hasDerivWithinAt_const | simp [pressureGradient, pressureJet_zero, contDiff_const, rawTimeDerivative]

def changeTime {T' hT S a}
    (G : ProfileRegularity T hT S a) (h : T = T') hT' :
    ProfileRegularity T' hT' S a := h ▸ G

variable {p : ℕ} {a : ℕ → Profile} (G : ∀ i < p, ProfileRegularity T hT S (a i))
def prefixFields : PrefixFields T p a where
  high i hi := (G i hi).high
  mean i hi := (G i hi).mean
  corrector i hi := (G i hi).corrector
end ProfileRegularity
section
variable {N} {a : ℕ → Profile}

namespace ProfileRegularity

variable {S} (hT : 0 < T) (G : ∀ i ≤ N, ProfileRegularity T hT.le S (a i))

def tailSumField
    (C : CoefficientData period T O) (ha : a 0=0) (κ : ℝ) :
    Field T (fun z ↦ ∑ n ∈ tailGrades N, κ^n • recursiveGrade O N a z n) := by
  refine' let F : PrefixFields T (N+1) a := prefixFields fun i hi ↦ G i _
    let J := F.knownJet O le_add_self
    let H := G N le_rfl
  let L := (Field.linearPart C.strain H.corrector H.correctorDerivative hT H.corrector_time O.interval C.interval_eq).add $
    Field.slowPressure C.inverse _ H.pressure
  let tg n hn : Field T (recursiveGrade O N a · n) :=
      ((Field.select (n=N+1) L $ .zero T).add $
        (Field.convolution (N+1) n _ fun i j ↦ SpatialJetField.slowAdvection C.inverse (J i) $ J j).add $
        Field.convolution (N+1) (n+1) _ fun i j ↦ SpatialJetField.fastAdvection C.normal (J i) $ J j).congr $ by
          intros
          apply recursiveGrade_tail
          assumption'
    (Field.finsetSum (tailGrades N).attach _ fun q ↦ (tg q.1 _).smul $ κ^q.1).congr $ by
      intros
      rw [← sum_attach]
      simp
  all_goals grind [tailGrades]

end ProfileRegularity
open ProfileRegularity

variable {D raw}

def ProfileRegularity.ofWave {v vt p hT} {O : Operators}
    (hO : O.curlCorrector = D.curlCorrector)
    (V : Field D.T v) (Vt : Field D.T vt) (Q : Field D.T $ pressureGradient p)
    (hpi : ∀ t, ContDiff ℝ ∞ (p ⟨t,·⟩))
    (ht : TimeDerivative hT V Vt)
    (hm : ZeroAngleMean v)
    (hs : ∀ t, V t ∈ Supported Space D.support_measurable)
    (hq : ∀ (t : EvolutionInterval D.T) x, x ∉ D.support → ∀ θ, p (t,x,θ) = 0) :
    ProfileRegularity D.T hT D.support (primaryProfile O v p) :=
  let C := (slowCorrectorField V hm).congr (raw' := O.curlCorrector v) $ by simp_all
  have hC := slowCorrectorField_time V Vt hm ht
  have hc := D.support_compact.isClosed
  ⟨V, .zero .., C, Q, Field.actualTimeDerivative D.T_pos ht,
    (Field.zero ..).congr $ by simp [rawTimeDerivative, primaryProfile],
    Field.actualTimeDerivative (V := C) D.T_pos hC,
    ht, fun _ ↦ hasDerivWithinAt_const .., hC,
    by intros; simp_all [primaryProfile, V.raw_eq, pointField_zero_outside hc hs],
    fun t x hx θ ↦ by
      -- the raw potential vanishes near `(x,θ)`, hence so does its curl
      simp [primaryProfile, hO, Data.curlCorrector, EulerMeanBoundary.curlMatrix,
        Filter.EventuallyEq.fderiv_eq $ ((hc.isOpen_compl.eventually_mem hx).prod_inl_nhds θ).mono fun y hy ↦
          show D.rawPotential v (t,y) = 0 by
            simp_all [Data.rawPotential, V.raw_eq, pointField_zero_outside hc hs,
              EulerPacketAngularPotential.potential, EulerAngleMeanZeroPrimitive.primitive,
              EulerAngleMeanZeroPrimitive.rawPrimitive]]
      rfl,
    fun t x hx θ ↦ by
      simp [primaryProfile, pressureGradient_eq_spatialDual, Filter.EventuallyEq.fderiv_eq $
        ((hc.isOpen_compl.eventually_mem hx).prod_inl_nhds θ).mono fun y hy ↦ hq t _ hy _],
    by intros; rfl, hpi, fun _ ↦ contDiff_const, by simp [primaryProfile, pressureJet_zero]⟩

def ProfileRegularity.primary (G : Forcing D raw)
    I (O : Operators) (hcorrector : O.curlCorrector = D.curlCorrector) :=
  ofWave hcorrector (G.vectorField I) (G.vectorDerivativeField I) (scalarGradientField _ _ _ $ G.scalar_eq_pointField I)
    (G.scalar_spatial_smooth I) (G.vectorField_time I) (G.vector_mean_zero I) (fun _ ↦ Subtype.prop _)
    (G.scalar_zero_outside I ·)

abbrev Field.PieceBound {r} (F : Field T r) hT
    (S : Scales $ EvolutionInterval T) (k : KnownPiece) R p :=
  let high j := UnitProfileBound F hT (S.high_pos j) R $ highShift j
  match k with
  | .high => high p
  | .mean => UnitProfileBound F hT (S.mean_pos p) R $ meanShift p
  | .corrector => high $ p-1

variable (D) {hT support support'} {a b : Profile}
def homogeneousPrimary I O :=
  primaryProfile O ((homogeneousForcing D).vector I) $ (homogeneousForcing D).scalar I

structure ProfileBudget (G : ProfileRegularity T hT support a)
    (S R p) : Prop where
  high : G.high.PieceBound hT S .high R p
  highDerivative : G.highDerivative.PieceBound hT S .high R p
  mean : G.mean.PieceBound hT S .mean R p
  meanDerivative : G.meanDerivative.PieceBound hT S .mean R p
  corrector : G.corrector.PieceBound hT S .high R p
  correctorDerivative : G.correctorDerivative.PieceBound hT S .high R p
  pressure : G.pressure.PieceBound hT S .high R p

theorem ProfileBudget.of_profile_eq {G : ProfileRegularity T hT support a} {S R p} (hG : ProfileBudget G S R p)
    {H : ProfileRegularity T hT support' b} (he : a = b) : ProfileBudget H S R p := by
  subst_vars
  cases hG
  constructor
  all_goals
    apply Field.WordBound.transfer
    with_reducible assumption
-- The grade recursion and the residual tail use the same normalized linear and pressure terms.
theorem ProfileBudget.linear_pressure_bounds {hT : 0 < T}
    {G : ProfileRegularity T hT.le support a} {S R p}
    (h : ProfileBudget G S R p) {C : CoefficientData period T O}
    (B : CoefficientBudget C) (hRc : sobolevCoefficientRadius LiftAxis B.Rc ≤ R) :
    let bound {raw} (F : Field T raw) a :=
      (F.normalized hT.le _ $ S.high_pos p).WordBound 6 R a $ highShift p
    bound (Field.linearPart C.strain G.corrector G.correctorDerivative hT G.corrector_time O.interval C.interval_eq)
      (1+B.multiplierCost) ∧ bound (Field.slowPressure C.inverse _ G.pressure) B.multiplierCost := by
  intro bound
  have hm {raw coef} {A : MatrixCoefficient T coef} {F : Field T raw}
      (hF : bound F 1) hA : bound (A.multiply F) _ :=
    (hF.multiply A _ _ B.Rc_nonneg B.amplitude_nonneg zero_le_one hRc hA).of_path_eq (fullMultiplier_weight ..).symm
  exact mul_one B.multiplierCost ▸ ⟨(h.correctorDerivative.add $ hm h.corrector B.strain_bound).of_path_eq $ map_add ..,
    hm h.pressure $ C.inverse.adjoint_bound B.inverse_bound⟩

section
variable {M} (hT : M.T = D.T) {O : Operators} (C : CoefficientData period M.T O) (hmean : O.meanSolve = meanSolve M) {p : ℕ} {a : ℕ → Profile}
def MF {support} (G : ∀ i < p, SourceProfile M support (a i)) (hp : 2 ≤ p) :=
  (prefixFields G).meanForcing M C (by omega) _ (G _ _).corrector_time (G _ $ by omega).pressure
variable {D} (G : ∀ i < p, SourceProfile M D.support (a i)) (hp : 2 ≤ p) in
def HF : Forcing D (highForce O p a) := by
  let F := prefixFields G
  let W := G (p-1) $ by omega
  have := period_pos.out.ne'
  have := C.period_eq
  have h1 := le_trans one_le_two hp
  have c := corrector_time W
  exact ((F.highForce C hp M.T_pos _ c W.pressure $ F.meanResultField M C h1 _ c W.pressure hmean).changeTime hT).transverseForcingOfRaw D
    (hT ▸ fun t x hx ↦ by
      have sj {r : VectorField} (h : ∀ t : EvolutionInterval M.T, ∀ x ∉ D.support, ∀ θ, r (t,x,θ) = 0) θ : slicedJet O.interval r (t,x,θ) = 0 := by
        simp [slicedJet, joinDerivative, C.interval_eq, h t x hx, derivWithin, fderivWithin_congr' (f₁ := (r ⟨·,_⟩)) (h ⟨·,·⟩ x hx θ) t.2, Filter.EventuallyEq.fderiv_eq $ ((D.support_compact.isClosed.isOpen_compl.eventually_mem hx).prod_inl_nhds _).mono fun y hy ↦ h t _ hy _]
      have := sj W.corrector_zero
      have hJ {i} : AngleIndependentJet fun θ ↦ knownJets O p a (t,x,θ) i := by
        unfold knownJets history velocityJet
        split_ifs with h1
        rotate_left
        rcases G i h1 with P
        simpa [sj P.high_zero, sj (G (i-1) $ by omega).corrector_zero] using P.mean.slicedJet_angleIndependent _ P.mean_angle t x
        all_goals constructor
        all_goals simp_all
      have := W.pressure_zero t
      simp_all [highForce, meanForce, angleMean, sj (G 1 hp).high_zero, knownForce, slowPressure, pressureGradient, nonlinearGrade, EulerFiniteGrades.convolution, slowAdvection, fastAdvection, hJ.value, hJ.spatial, hJ.angular, C.inverse.raw_eq]) $ hT ▸ fun t x ↦ by
      erw [intervalIntegral.integral_sub, mean_primary_integral_zero C.normal (F.high 1 hp)]
      any_goals simp_all [meanForce, angleMean, Continuous.intervalIntegrable, (F.knownForce C h1 M.T_pos _ c W.pressure).raw_angle_continuous, (SpatialJetField.fastAdvection C.normal (.ofField _ $ F.meanResultField M C h1 _ c W.pressure hmean) $ .ofField _ $ F.high 1 hp).raw_angle_continuous]
      intros
      rw [meanResult, hmean, meanSolve]
      split <;> rfl
end

theorem realizedProfileStep {O a p r} (hp : 2 ≤ p)
    (G : Forcing M $ meanForce O p $ profiles O a)
    (hm : O.meanSolve = meanSolve M) (hv : O.highSolve (highForce O p $ profiles O a) = r) :
    profiles O a p = ⟨r.1, (choice ⟨G⟩).vector, O.curlCorrector r.1, r.2, (choice ⟨G⟩).scalar⟩ := by
  simp_all [profiles_step, step, meanResult, meanSolve_of_admissible M ⟨G⟩]

theorem JointOdd.matrix_apply {f} (hf : JointOdd T f) (A : Domain → EndSpace)
    (hA : JointEven T A) :
    JointOdd T fun z ↦ A z $ f z := by simp_all

theorem known_odd {O N a S} (hT : 0 < T) (C : CoefficientData period T O) (G : ∀ i < N+1, ProfileRegularity T hT.le S $ a i) (H : ∀ i < N+1, ProfileParity T $ a i) (E : CoefficientEven T O) :
    (JointOdd T fun z ↦ linearPart (O.strain z) (slicedJet O.interval (a N).corrector z) + slowPressure (O.inverseFrame z) (pressureJet (a N).highPressure z)) ∧ ∀ M n, JointOdd T fun z ↦ nonlinearGrade M n (O.inverseFrame z) (O.normal z) (knownJets O (N+1) a z) := by
  rcases H N N.lt_succ_self with Q
  constructor
  intro t x θ
  rcases Field.raw_hasDerivWithinAt (G N $ lt_add_one N).corrector_time t with A
  have := (uniqueDiffOn_Icc hT _ t.2).eq_deriv _ (A _ _) $ (A x θ).neg.congr_of_mem (Q.corrector ⟨·,·⟩ x θ) t.2
  have := Q.pressure t
  simp_all [pressureGradient, rawTimeDerivative, linearPart, slowPressure, C.interval_eq, slicedJet, joinDerivative, timeDirection, E.strain, E.inverse, Q.corrector, Prod.mk_zero_zero]
  abel
  have hv i : JointOdd T (knownJets O (N+1) a · i |>.1) := by
    intro t x θ
    unfold knownJets history velocityJet
    split_ifs
    all_goals simp (disch := apply H; omega) [slicedJet, ProfileParity.high, ProfileParity.mean, ProfileParity.corrector]
    abel
  intro M n t x θ
  simp [nonlinearGrade, EulerFiniteGrades.convolution, ← sum_neg_distrib, apply_ite, slowAdvection, fastAdvection, E.inverse, E.normal, hv]
  let J := (prefixFields G).knownJet O le_add_self
  simp [spatialInjection, angleDirection, (J _).spatial_eq, (J _).field.raw_fderiv_even_of_odd $ hv _]
  abel

omit [CompleteSpace U] in

/-- Both packet branches use the same parity induction on the realized profiles. -/
theorem profileParityTower {O a} (hT : M.T = D.T)
    (C : CoefficientData period M.T O) (hmean : O.meanSolve = meanSolve M)
    (W : ∀ p, SourceProfile M D.support (profiles O a p))
    (E : CoefficientEven M.T O) (eM : EvenData M) (base : ProfileParity M.T a)
    (high : ∀ {r} (_ : Forcing D r), JointOdd D.T r →
      ProfileParity D.T (primaryProfile O (O.highSolve r).1 (O.highSolve r).2))
    p : ProfileParity M.T (profiles O a p) := by
  induction p using Nat.strong_induction_on
  rename_i p ih
  rcases p with _ | _ | p
  · constructor
    all_goals simp [pressureGradient, pressureJet_zero]
  · simpa using base
  let j := p+2
  let Wp i (_ : i < j) := W i
  let hm := Nonempty.intro $ MF C Wp le_add_self
  have hk : JointOdd _ $ knownForce O j _ := (known_odd M.T_pos C Wp ih E).elim fun K1 K2 ↦ (K1.add $ K2 _ _).neg
  have hf : JointOdd M.T $ meanForce O j $ profiles O a := fun t x θ ↦ by
    simp [meanForce, C.period_eq, angleMean, (by
      funext s
      simpa using hk t x $ -s), intervalIntegral.integral_comp_neg (knownForce O j (profiles O a) ⟨t,x,·⟩), (by simpa using (((prefixFields Wp).knownForce C le_add_self M.T_pos _ (W _).corrector_time (W _).pressure).raw_periodic t x).intervalIntegral_add_eq (-period) 0)]
  have hmOdd : JointOdd _ (choice hm).vector := open EulerMeanTimeReflection EulerMeanBoundary EulerMeanFixedSymmetry EulerTransverseFixedEvolution EulerTimeH1Reconstruction in fun t x _ ↦ by
    let G := choice hm
    have hm {A} (hA : ∀ x, A (-x) = A x) u : multiplier A (reflection u) = reflection (multiplier A u) := by
      ext1
      filter_upwards [multiplier_ae A $ reflection u, reflection_ae u, reflection_ae $ multiplier A u, measurePreserving_reflection.quasiMeasurePreserving.ae $ multiplier_ae A u]
      simp_all
    rcases (hm $ eM.frame ·) with hF
    rcases (hm $ eM.frameDerivative ·) with hF1
    rcases Function.Involutive.surjective $ timeSolenoidalReflection_involutive M.T with hs
    have hb z : reflection (M.boundary z) = M.boundary (reflection z) :=
      (fun H K ↦ mixedBoundaryOperator_covariant (.neg _) contDiff_neg contDiff_neg measurePreserving_reflection measurePreserving_reflection (-1) ⟨⟨reflection, reflection, reflection_involutive, reflection_involutive⟩, reflection.norm_map⟩ reflection_ae reflection_ae H H _ _ _ _ K K z)
        (fun g x _ ↦ by simpa using fderiv_neg_reflect g x) fun x ↦ by simp [scaledCutoff, outerCutoff_even]
    let S := M.coordinateSolver G.lp
    have : timeSolenoidalReflection _ S = M.coordinateSolver (-G.lp) :=
      (coerciveInverse_intertwine _
      hs _ _ _ _ _ _ M.fixedCoercivity_pos M.fixed_coercive M.fixed_coercive
      (fixedMeanOperator_cov _ _ reflection solenoidalReflection (congrFun rfl) _ _ _ _ _
        hF hF1 (hm $ eM.curvature ·)
        (by simp [hm eM.initialStrain, ← hb])
        hs)
      (fixedMeanPrimitive_cov _ reflection solenoidalReflection (congrFun rfl) hF hF1) _).symm.trans
        $ congrArg M.coordinateSolver $ (pathLp_map ..).trans $ (congrArg _ $ ContinuousMap.ext fun t ↦ by
          ext1
          filter_upwards [reflection_ae $ G.path t, measurePreserving_reflection.quasiMeasurePreserving.ae $ G.raw_ae t 0, G.raw_ae t 0, Lp.coeFn_neg $ G.path t] with x
          simp_all [← hf t x 0]).trans $ map_neg (pathLpOperator _) _
    rcases velocityLp_h1 _ _ _ _ _ M.frameLower_pos M.frame_lower _ _ (solenoidalFrame_hasDerivWithinAt _ M.opF_time) _ (solenoidalFrame_hasDerivWithinAt _ $ operatorPath_hasDerivWithinAt _ _ M.derivative_time) (by simp [solenoidalFrame, M.opF2_eq, ContinuousLinearMap.comp_assoc]) M.T_pos M.coordinate_weak G.lp with ⟨v, hac, hae, hder⟩
    rcases hac.continuousOn.mono Icc_subset_uIcc with hc
    have hu : reflection (G.velocityPath t) = -G.velocityPath t :=
      (show G.velocityPath t = _ from congrArg (M.opF t ∘ Subtype.val) $ reconstruction_eq_path _ M.T_pos _ _ v hac hae hder t) ▸ (hF t _).symm.trans ((congrArg _ $ congrArg Subtype.val $ Measure.eqOn_Icc_of_ae_eq volume M.T_pos.ne (by
            filter_upwards [timeSolenoidalReflection_ae _ S,
              hae, Lp.coeFn_neg S]
            simp_all [S])
          (solenoidalReflection.continuous.comp_continuousOn hc) hc.neg t.property).trans $ map_neg _ _)
    rcases G.vectorForcing.raw_continuous t 0 with hc
    rcases G.vectorForcing.raw_ae t 0 with ha
    exact congrFun (Measure.eq_of_ae_eq (((reflection_ae _).trans $ measurePreserving_reflection.quasiMeasurePreserving.ae ha).symm.trans $ hu ▸ (Lp.coeFn_neg _).trans ha.neg)
      (hc.comp continuous_neg) hc.neg) x
  exact realizedProfileStep M le_add_self hm.some hmean rfl ▸ {(hT ▸ high (HF hT C hmean Wp le_add_self)) (fun t x θ ↦ by
    simp [highForce, hk, hf, meanResult, hmean, meanSolve_of_admissible M hm, fastAdvection, angleDirection, slicedJet, joinDerivative, E.normal, hmOdd, (W 1).high.raw_fderiv_even_of_odd (ih 1 p.one_lt_succ_succ).high, -profiles_one]
    abel) with mean := hmOdd}
end
-- Merged_PacketKnownTermBounds

theorem ProfileBudget.unnorm {hT} {S : Scales $ EvolutionInterval T} {R p raw} {F : Field T raw} {g hg d} (h : (F.normalized hT g hg).WordBound 6 R 1 d)
    (hb : ∀ t, g t ≤ S.H0^(2*p)) : F.WordBound 6 R (S.H0^(2*p)) d := by
  simpa using h.remove_profile hT (pow_nonneg S.H0_pos.le _) hb

-- Merged_PacketFiniteAssemblyBounds

-- Merged_PacketSourceResidual
open EulerTransversePacketProvider.Forcing ProfileRegularity
structure SourceCoefficientAgreement (M : Data)
    (D : Data U) : Prop where
  inverse : ∀ (t : EvolutionInterval M.T) x, M.FInv t x = D.FInv (D.clamp t) x
  strain : ∀ (t : EvolutionInterval M.T) x, M.M t x = D.M (D.clamp t) x

-- Supply the common residual proof with the branch's pressure and transverse equations.
open EulerPacketResidual Prod in
def residualCore high {u π}
    (A : SourceCoefficientAgreement M D) N (hN : 1 ≤ N) (κ : ℝ) (hk : κ ≠ 0) :=
  let O : Operators := { sourceOperators M (.zero D) with highSolve := high }
  let a := profiles O (primaryProfile O u π)
  let R interval z := slicedMomentumResidual interval κ (O.inverseFrame z) (O.strain z) (O.normal z)
    (fieldSum (N+1) κ $ assembledVelocity N a) (fieldSum (N+1) κ $ assembledPressure N a) z
  fun (C : CoefficientData period M.T O) (W : ∀ i, SourceProfile M D.support (a i))
      (equations : ∀ (t : EvolutionInterval M.T) x θ,
        let z : Domain := (t,x,θ)
        ⟪O.normal z,u z⟫=0 ∧
        linearPart (O.strain z) (slicedJet O.interval u z)+fastPressure (O.normal z) (pressureJet π z)=0 ∧
        (∀ p, 2 ≤ p → p ≤ N → ⟪O.normal z,(a p).high z⟫=0) ∧
        (∀ p, 2 ≤ p → p ≤ N → linearPart (O.strain z) (slicedJet O.interval (a p).high z)+
          fastPressure (O.normal z) (pressureJet (a p).highPressure z)=highForce O p a z)) ↦
    (tailSumField (N := N) M.T_pos (fun i _ ↦ W i) C (profiles_zero ..) κ).congr
      (raw' := R $ EvolutionInterval M.T) fun t x θ ↦ by
        rcases equations t x θ with ⟨htan,hprimary,hhigh,hhighEquation⟩
        set z : Domain := (t,x,θ)
        have hP m π p (hp : p ≤ N) : fastPressure m (assemble N (fun i ↦ pressureJet (a i).meanPressure z) π $ p+1) = fastPressure m (π p) := by
          unfold assemble shiftUp truncate
          split_ifs
          all_goals simp_all [fastPressure, (W _).meanPressure_angle]
        have hq i t x := ((W i).meanPressure_smooth t).differentiable nofun x
        have hp' i t x := ((W i).highPressure_smooth t).differentiable nofun x
        let SD (f : VectorField) := DifferentiableWithinAt ℝ (f ⟨·,z.2⟩) O.interval z.1 ∧ DifferentiableAt ℝ (f ⟨z.1,·⟩) z.2
        have hF K u (h : ∀ n, SD (u n)) : slicedJet O.interval (fieldSum K κ u) z = evaluate K κ fun n ↦ slicedJet O.interval (u n) z := by
          ext
          all_goals simp [slicedJet, fieldSum, evaluate, joinDerivative_apply, fst_sum, snd_sum, derivWithin_fun_const_smul_field, derivWithin_fun_sum fun n _ ↦ (h n).1.fun_const_smul (κ^n), fderiv_fun_sum fun n _ ↦ (h n).2.fun_const_smul (κ^n), fderiv_fun_const_smul (h _).2]
        have slice {v vt} {V : Field _ v} {Vt : Field _ vt}
            (h : TimeDerivative M.T_nn V Vt) : SD v :=
          ⟨(Field.raw_hasDerivWithinAt h ..).differentiableWithinAt,
            (V.raw_smooth t).differentiable nofun _⟩
        have hA i := slice (W i).high_time
        have hB i := slice (W i).mean_time
        have hC i := slice (W i).corrector_time
        have hmeanEquation p (hp : 2 ≤ p) : linearPart (O.strain z) (slicedJet O.interval (a p).mean z)+
            slowPressure (O.inverseFrame z) (pressureJet (a p).meanPressure z)=meanForce O p a z := by
          rcases MF C (fun i _ ↦ W i) hp with G
          simp [z, a, realizedProfileStep M hp G rfl rfl]
          convert (choice ⟨G⟩).jet_equation t x θ using 4
          all_goals simp [O, sourceOperators, Data.inverseFrame, A.inverse, EulerMeanPacketProvider.Data.strain, EulerTransversePacketProvider.Data.strain, A.strain]
        have sja {f g} (hf : SD f) (hg : SD g) :
            slicedJet O.interval (f+g) z = slicedJet O.interval f z + slicedJet O.interval g z := by
          ext
          all_goals simp [slicedJet, joinDerivative_apply, derivWithin_fun_add hf.1 hg.1, fderiv_fun_add hf.2 hg.2]
        have hJ n : slicedJet O.interval (assembledVelocity N a n) z = assembledJets O N a z n := ?_
        change R O.interval z = _
        unfold R tailGrades slicedMomentumResidual assembledPressure
        rw [pressureJet_fieldSum, hF]
        have hb M (B : type_of% (slowAdvection 0)) u : B (evaluate M κ u) (evaluate M κ u) = evaluate (2*M) κ (convolution M B u u) := by
          clear * -
          simp [evaluate, EulerFiniteGrades.convolution, smul_sum, smul_smul]
          rw [sum_comm]
          simp (disch := grind) [sum_comm (s := range $ 2*M+1), ite_eq_left, pow_add, pow_mul_comm]
        have hi M (v : ℕ → Space) (h : M ≤ 2*N+2) (hv : v 0=0) : κ⁻¹ • evaluate M κ v = evaluate (2*N+2) κ (shiftDown M v) := by
          rw [← evaluate_truncate_extend M _ h.step]
          simp [evaluate, sum_range_succ', hv, smul_sum, smul_smul, pow_succ', shiftDown, hk]
        simp_all [pressureJet_assemble]
        unfold recursiveGrade coefficient
        refine (?_ : _ = evaluate (2*N+2) κ _).trans (sum_subset (by intro; simp; omega) fun n h h' ↦ smul_eq_zero_of_right _ ?_).symm
        simp (disch := omega) [evaluate_add, evaluate_truncate_extend, mul_add, map_evaluate]
        rw [hi _ _ (by omega), hi _ _ (by omega)]
        on_goal 3 =>
          have hn : n ≤ N := by simp at h h'; omega
          rcases n with _ | n
        iterate 3 simp [a, assembledJets, assemble_zero, slicedJet_zero', pressureJet_zero, shiftDown, truncate, convolution_eq_range, sum_range_succ, hP]
        simp (disch := omega) [assembledJets, shiftDown, assemble_interior, hP]
        rcases n with _ | n
        simp_all [a, primaryProfile, slicedJet_zero', pressureJet_zero, convolution_eq_range, sum_range_succ, assemble_zero, assemble_interior, fastAdvection_tangent_left (slicedJet ..) _ htan]
        · linear_combination (norm := skip) hhighEquation _ le_add_self hn + hmeanEquation _ le_add_self
          rw [← assembledJets]
          unfold highForce knownForce nonlinearGrade
          rw [convolution_strict_congr _ _ _ _ $ knownJets O (n+2) a z, convolution_next_delta _ _ le_add_self _ (knownJets O (n+2) a z) _ $ slicedJet _ (a $ n+2).high z+_]
          any_goals simp (disch := omega) [a, ← assembledJets_eq_velocityJet _ _ _ $ profiles_zero .., fastAdvection_tangent_left (slicedJet ..) _ $ hhigh _ le_add_self hn, fastAdvection_tangent_left (slicedJet ..) _ htan, convolution_eq_range, knownJets, history, show velocityJet O.interval a z 1=slicedJet O.interval u z by simp [a, primaryProfile, velocityJet, slicedJet_zero']]
          abel!
          any_goals simp +contextual (disch := omega) [ite_eq_left, velocityJet, profiles_step, step]
          abel
          all_goals omega
        all_goals
          intros
          unfold SD assembledVelocity assembledJets assemble shiftUp truncate at *
          repeat' split
        all_goals simp [slicedJet_zero', differentiableWithinAt_const, DifferentiableWithinAt.fun_add, *]

/-- Run the mean recursion once; each branch supplies the realized transverse solve. -/
def profileTower (hT : M.T = D.T) {O} (C : CoefficientData period M.T O)
    (hmean : O.meanSolve = meanSolve M)
    (high : ∀ {r} (_ : Forcing D r),
      ProfileRegularity D.T D.T_nn D.support
        (primaryProfile O (O.highSolve r).1 (O.highSolve r).2))
    {a} (base : SourceProfile M D.support a) p :
    SourceProfile M D.support (profiles O a p) := by
  refine Nat.strongRecOn p fun p ih ↦ ?_
  rcases p with _ | _ | p
  exact profiles_zero _ _ ▸ .zero ..
  exact profiles_one _ _ ▸ base
  let G := MF C ih le_add_self
  let B := choice ⟨G⟩
  let H := (high $ HF hT C hmean ih le_add_self).changeTime hT.symm M.T_nn
  rw [realizedProfileStep M le_add_self G hmean rfl]
  exact { H with
    mean := B.vectorCylinderField
    meanDerivative := Field.actualTimeDerivative M.T_pos B.vectorCylinderField_time
    mean_time := B.vectorCylinderField_time
    mean_angle _ _ _ := rfl
    meanPressure_smooth := B.scalar_spatial_smooth
    meanPressure_angle := B.scalar_angle_jet }

section
variable (hT : M.T = D.T) (I Iprimary : InitialData D)

variable {D} in
def sourceProfiles :=
  profiles (sourceOperators M I) $ homogeneousPrimary D Iprimary $ sourceOperators M I
variable (p : ℕ)
variable {D} in
def sourceProfileWitness :
    SourceProfile M D.support $ sourceProfiles M I Iprimary p :=
  profileTower M D hT (sourceCoefficientData M I hT) rfl
    (fun G ↦ by
      simpa [sourceOperators, EulerTransversePacketProvider.highSolve, dite_eq_left $ Nonempty.intro G] using
        primary _ I _ rfl)
    ((primary (homogeneousForcing D) Iprimary _ rfl).changeTime hT.symm _) p

variable {M D Iprimary p} in
theorem source_step (hp : 2 ≤ p) :
    let W i (_ : i < p) := sourceProfileWitness M hT I Iprimary i
    let C := sourceCoefficientData M I hT
    let Fh := HF hT C rfl W hp
    let G := choice ⟨Fh⟩
    let F := MF C W hp
    let H := choice ⟨F⟩
    sourceProfiles M I Iprimary p = ⟨vector G I, H.vector, D.curlCorrector $ G.vector I, G.scalar I, H.scalar⟩ := by
  intros
  exact realizedProfileStep M hp ‹_› rfl $ dite_eq_left ..
include hT

variable {M D I Iprimary p} in
theorem source_high_tangent {t x θ} :
    inner ℝ (D.normalField (t,x,θ)) ((sourceProfiles M I Iprimary p).high (t,x,θ)) = 0 := by
  rcases p with _ | _ | p
  all_goals simp [↓source_step hT, vector_tangent, sourceProfiles, homogeneousPrimary, primaryProfile]

def sourceResidualField Cagree N hN κ hk :=
  residualCore M D _ Cagree N hN κ hk (sourceCoefficientData M I hT)
    (sourceProfileWitness M hT I Iprimary) fun t x θ ↦
    (show (sourceOperators M I).interval = _ from congrArg EvolutionInterval hT) ▸ ⟨vector_tangent ..,
      jet_equation _ Iprimary ⟨t, hT ▸ t.2⟩ x θ,
      fun _ _ _ ↦ source_high_tangent hT,
      fun _ hp _ ↦ (show profiles _ _ _ = _ from source_step hT I hp) ▸ jet_equation _ I ⟨t,hT ▸ t.2⟩ x θ⟩

end
section
variable (I Iprimary : InitialData D) (hT : M.T = D.T) (eM : EvenData M) (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support) (hF : ∀ t, Function.Even (D.F t)) (hDM : ∀ t, Function.Even (D.M t)) (hI : reflection I.value.1 = -I.value.1) (hIprimary : reflection Iprimary.value.1 = -Iprimary.value.1)
include hF in
theorem sourceCoefficientEven
    (hM : ∀ t, Function.Even (D.M t)) :
    CoefficientEven M.T (sourceOperators M I) where
  inverse _ x _ := D.inverse_even hF _ x
  strain _ x _ := hM _ x
  normal _ x _ := by simp [sourceOperators, Data.normalField, D.inverse_even hF]
variable {D} in
omit [CompleteSpace U] in
include hF hDM in
open EulerAngleMeanZeroPrimitive EulerCylinderAngleAverage in
theorem responseParity {r v} (G : Forcing D r) (V : Field D.T v)
    (hr : JointOdd D.T r) (hV : ∀ t, reflection (V t) = -V t)
    (h0 : ∀ t, average (V t) = 0) :
    ProfileParity D.T ⟨v, 0, D.curlCorrector v, fun z ↦
      pointPressure D.M D.normalLower_pos D.normal_lower
        G.path_orbit V.orbit (D.clamp z.1) (z.2.1,z.2.2), 0⟩ := by
  have hv t := V.raw_odd_of_reflection_neg t $ hV t
  have po p (heven : JointEven D.T p) : JointOdd D.T (pressureGradient p) := by
    intro t x θ
    have := @fderiv_comp_smul ℝ _ _ _ _ _ _ _ (fun y ↦ p (t,y.1,y.2)) (x,θ) (-1)
    simp_all [pressureGradient_eq_spatialDual, heven t]
  refine ⟨hv, .zero _, ?_, po _ ?_⟩
  intro t x θ
  have hm y : (∫ s in 0..period, v (t,y,s)) = 0 := by
    simpa [V.raw_eq] using (pointField_mean_zero_iff V.orbit t).1 (h0 t) y
  have := @fderiv_comp_smul ℝ _ _ _ _ _ _ _ (D.rawPotential v ⟨t,·⟩) (x,θ) (-1)
  simp_all [Data.curlCorrector, D.inverse_even hF, ← curlOperator_apply, Data.rawPotential,
    EulerPacketAngularPotential.potential, ← primitive_map, V.raw_angle_continuous, hv t,
    ← congrFun (primitive_reflection period (ne_of_gt out) _ _ (V.raw_periodic t _) _)]
  intro t y θ
  rcases pointResidual_mean (M := D.M) D.normalLower_pos D.normal_lower G.path_orbit V.orbit t G.mean_zero h0 with hm
  rcases pointResidual_continuous D.M _ _ D.normalLower_pos D.normal_lower _ _ G.path_orbit V.orbit t with hc
  simp only [D.clamp_coe, pointPressure_integral, primitiveField_cover _ hc hm,
    ← congrFun $ primitive_reflection period (ne_of_gt out) _ (by fun_prop) (by simp) $ hm $ -y]
  congr! with s
  simp only [residualValue, ← G.raw_eq, ← V.raw_eq, hr, hv, EulerTransverseBoundedFrame.normalCoefficient_apply, D.inverse_even hF, hDM t y, map_neg, inner_neg_right]
  ring

include hT eM hSym hF hDM hI hIprimary
theorem sourceProfiles_parity : ∀ p, ProfileParity M.T $ sourceProfiles M I Iprimary p :=
  have wave {r X} {G : Forcing D r} hX hr :=
    responseParity hF hDM G (vectorField G X) hr
      (velocityPath_reflection_neg G X hSym hF hDM hr hX) $ vam G X
  profileParityTower M D hT (sourceCoefficientData M I hT) rfl
    (sourceProfileWitness M hT I Iprimary) (sourceCoefficientEven M D I hF hDM) eM
    (hT ▸ wave hIprimary (by simp))
    fun G ↦ by
      simp only [sourceOperators, EulerTransversePacketProvider.highSolve, dite_eq_left (Nonempty.intro G)]
      exact wave hI
end
variable (hTime : M.T = D.T) (I Iprimary : InitialData D) (κ : ℝ) (m)

def sourcePressureWitness N r :
    GradientWitness M.T κ m $ fieldSum (N+1) r
      $ assembledPressure N $ sourceProfiles M I Iprimary :=
  let high {J : InitialData D} {raw} (G : Forcing D raw) : GradientWitness M.T κ m (G.scalar J) :=
    (GradientWitness.compact _ (scalar_eq_pointField _ _) _ D.support_compact (scalar_zero_outside _ _ ·)).changeTime hTime.symm
  GradientWitness.ofProfiles N r rfl (high $ homogeneousForcing D) fun i hi ↦
    (show profiles _ _ i = _ from source_step hTime I hi) ▸ ⟨Forcing.pressureGradientWitness _ κ m, high _⟩

end EulerPacketCylinderField
-- Merged_TransversePacketPrimaryBounds
def EulerCylinderDirichlet.Coefficients.endpointForcingCost (ι : Type*) [Fintype ι] q T Rc C1 :=
  6*sobolevCoefficientAmplitude ι q Rc C1*T⁻¹
variable [CompleteSpace U] {D : Data U} {τ hTau htT} {B : InitialHistory D hTau htT}

abbrev scaledWaveRadius C R A B pressure :=
  max R $ max (A*C) $ max (108*B^2*(period*A)*C) $ 3*pressure*C

namespace EulerTransversePacketPrimary
variable {q} (L : EulerTransversePacketJoin.Budget D τ hTau htT B ι q)
def primaryNeed :=
  let f := endpointForcingCost ι q τ L.Rc L.C₁
  let r := sobolevCoefficientRadius ι L.Rc+1
  let c := (D.initial hTau htT.le).frameLower
  let gram v := 2*gramBlockCost ι q c L.Rc L.C₀
    (accelerationBlockAmplitude ι q L.Rc L.C₀ L.C₁ f v)*r
  max (2*blockCost ι q τ L.Rc L.C₀ L.C₁ L.CH c f*r) $
    max (gram 1) $ max (gram $ traceCost τ) $
      2*forwardSobolevCost ι q (D.T-τ) L.C (τ⁻¹+traceCost τ)
        (forcingCost ι q L.Ri L.C₀*0) (18*L.Ri*L.C₀*L.C₁) (4*L.Ri)*
        (sobolevCoefficientRadius ι (4*L.Ri)+1)

def Budget := primaryNeed L ≤ L.R

namespace Budget

variable {L}

def velocityCost (_ : Budget L) := 3*sobolevCoefficientAmplitude ι q L.Rc L.C₀*(τ⁻¹+traceCost τ)+3*sobolevCoefficientAmplitude ι q L.Rc L.C₀

def derivativeCost (_ : Budget L) := 3*sobolevCoefficientAmplitude ι q L.Rc L.C₁*(τ⁻¹+traceCost τ)+3*sobolevCoefficientAmplitude ι q L.Rc L.C₀+physicalCost ι q L.Ri L.C₀ L.C₁ 0 1

variable {L : EulerTransversePacketJoin.Budget D τ hTau htT B LiftAxis q}
  (H : Budget L) (N : NormalBudget D q L.R)

theorem cost_nonneg : 0 ≤ H.velocityCost ∧ 0 ≤ H.derivativeCost := by
  have := (inverseRadius_bounds (Data.frameLower_pos _) L.Rc_nonneg L.forward_inverse).1
  cases L
  unfold velocityCost derivativeCost physicalCost coordinateCost forcingCost sobolevCoefficientAmplitude sobolevCoefficientRadius traceCost
  constructor
  all_goals positivity

def commonCost := H.velocityCost+H.derivativeCost
def pressureAmplitude := wavePressure N 0 H.commonCost

theorem commonCost_nonneg : 0 ≤ H.commonCost := H.cost_nonneg.elim add_nonneg

variable (Y : InitialData D) (A) (hA : 0 ≤ A) (d)
  (hYb : OrbitBound q (translate · (Y.value : CylinderL2 U)) L.R A d)

include hA hYb in
open Wave in
theorem amp :
    ResponseBound q L.fullProfile_pos (primaryWave htT B Y).paths
      L.R (H.commonCost*A) (d+3) := by
  obtain ⟨hWeak,hStrong,hUniform,hForward⟩ := by simpa only [Budget, primaryNeed, max_le_iff] using H
  refine' pair_amplitude_bounds (fun _ I ↦ (primaryWave htT B I).paths)
    (fun _ _ ↦ ⟨velocityPath_orbit _, derivativePath_orbit _⟩)
    (fun _ _ _ _ a _ h ↦ by
      refine' paths_eq_smul (smul_zero a).symm ..
      all_goals
        simp [primaryWave, EulerTransversePacketEndpoint.velocityPath, EulerTransversePacketEndpoint.derivativePath, h, forwardInitial]
        rfl)
    (fun _ I _ hI ↦ _) (zeroForcing _) Y hA
    (fun n ↦ by simpa [zeroForcing, HistoryData.forcingPath] using le_trans (block_nonneg ..) $ hYb n) hYb
  let Id := D.initial hTau htT.le
  let Dc := B.coefficients
  cases L.radius_bounds
  rcases L.historyJetBounds with ⟨bQ, bQ1, bH⟩
  rcases L.historyProduct with P
  rcases L.joinBlock with J
  cases L
  rename_i gp gi _ nm no ss nh r _ c _ _ _ R hr h0 h1 e f hl fb fdb hb _ _ _ fi fr _ pr _ hR1 hR2
  refine (fun hQ hQ1 hH ht hIo ↦ ?_) Id.frame.translation_contDiff Id.frameDerivative.translation_contDiff B.H.translation_contDiff (inv_nonneg.2 hTau.le) I.orbit
  rcases add_nonneg ht $ traceCost_nonneg τ hTau.le with hc
  rcases Dc.endpointForcing_orbit_contDiff hQ1 _ hIo with hf
  let A0 := endpointForcingCost LiftAxis q τ r c
  have hA0 : 0 ≤ A0 := by
    unfold A0 endpointForcingCost sobolevCoefficientAmplitude sobolevCoefficientRadius
    positivity
  have k0 : OrbitBound q (pathTranslate · (τ⁻¹ • const (EvolutionInterval τ) (I.value : CylinderL2 U))) R τ⁻¹ d := fun n ↦ by
    simp
    grw [block_smul_le (constantPath_orbit_contDiff hIo), abs_of_nonneg ht, constantPath_block_le q hIo, hI, one_mul]
  rcases endpointConstant_orbit_contDiff (T := τ) _ hIo with hz
  have kf : OrbitBound q (pathTranslate · (Dc.endpointForcing I.value)) R A0 d := fun n ↦
    le_of_le_of_eq (block_restore_bound (product_orbit_contDiff _ hQ1 hz) zero_le_two (fun _ ↦ map_smul ..) n 0 $ P _ hz h1 ht bQ1 k0 n) $ by
      unfold A0 endpointForcingCost
      ring
  have kc : OrbitBound q (pathTranslate · (Dc.endpointCoordinate I.value)) R (τ⁻¹+traceCost τ) (d+2) := fun n ↦ by
    simp [endpointCoordinate_eq_forced, add_mul]
    exact le_trans (block_sub_le hz (Dc.velocityPath_orbit_contDiff hQ hQ1 hH _ hf) n 0) $ add_le_add (le_trans (k0 n) $ mul_le_mul_of_nonneg_left (majorant_mono_shift _ hR1 _ _ n le_self_add) ht) $ Dc.continuousVelocity_block_bound _ standard_norm_TransversePacketJoinedBounds q hQ hQ1 hH hr h0 h1 e hA0 bQ bQ1 bH hWeak hStrong hl _ hf d kf n 0
  have kc3 n := le_trans (kc n) $ mul_le_mul_of_nonneg_left (majorant_mono_shift _ hR1 _ (d+3) n $ by omega) hc
  rcases Dc.endpointCoordinate_orbit_contDiff hQ hQ1 hH _ hIo with hv
  exact (fun F1 F2 F3 hterm ha hM ↦ ⟨fun n ↦ le_trans (J (match_v _) (past_orbit _) (Forcing.velocityPath_orbit ..) n) $ le_trans (add_le_add (P _ hv h0 hc bQ kc3 n) $ (zeroForcing _).source_velocity_normalized_bound (I := forwardInitial ..) (hg := gp) standard_norm_TransversePacketJoinedBounds nm no ss nh gi f hc le_rfl hr h0 h1 fi F1 F2 fr hForward pr F3 hterm hR2 n) $ by
      unfold commonCost velocityCost
      linarith [mul_nonneg H.cost_nonneg.2 $ hM n], fun n ↦ le_trans (J (match_d _) (pastD_orbit _) (Forcing.derivativePath_orbit ..) n) $ le_trans (add_le_add (le_trans (block_add_le (product_orbit_contDiff _ hQ1 hv) (product_orbit_contDiff _ hQ ha) n 0) $ add_le_add (P _ hv h1 hc bQ1 kc3 n) $ P Id.frame ha h0 zero_le_one bQ (fun n ↦ by
        rw [endpointAcceleration_eq_forced, ← neg_one_smul ℝ]
        simp only [map_smul]
        apply le_trans $ block_smul_le (Dc.accelerationPath_orbit_contDiff hQ hQ1 hH _ hf) n 0
        simpa using Dc.accelerationPath_block_bound _ standard_norm_TransversePacketJoinedBounds q hQ hQ1 hH hr h0 h1 e hA0 bQ bQ1 bH hWeak hStrong hl hUniform hf d kf n 0) n) $ (zeroForcing _).source_derivative_normalized_bound (I := forwardInitial ..) (hg := gp) standard_norm_TransversePacketJoinedBounds nm no ss nh gi f hc le_rfl hr h0 h1 fi F1 F2 fr hForward pr F3 hterm hR1 n) $ by
        unfold commonCost derivativeCost
        linarith [mul_nonneg H.cost_nonneg.1 $ hM n]⟩) (fun j t ↦ fb j _) (fun j t ↦ fdb j _) (by simp [zeroForcing]) (fun n ↦ le_trans (trace_block_le q hv _ n 0) $ kc n) (Dc.endpointAcceleration_orbit_contDiff hQ hQ1 hH _ hIo) (majorant_nonneg R (by linarith) (d+3) ·)

-- Merged_PacketPrimaryGradeBounds

variable {L : EulerTransversePacketJoin.Budget D _ _ htT B LiftAxis 6} (H : Budget L) (N : NormalBudget D 6 L.R) (C)

abbrev GradeGuards :=
  WaveGuards C L.R H.commonCost N.blockAmplitude (H.pressureAmplitude N)

def gradeRadius :=
  scaledWaveRadius C L.R H.commonCost N.blockAmplitude $ H.pressureAmplitude N

end EulerTransversePacketPrimary.Budget

namespace EulerPacketTerminalDatum

-- Merged_PacketPrimaryCommonRadius

-- Merged_PacketInitializedCanonicalRadius

open EulerTransversePacketPrimary EulerPacketCommonRadius EulerMeanPacketProvider EulerTransversePacketJoin.Budget EulerMeanPacketProvider.Budget EulerTransversePacketPrimary.Budget
/-! The literal common radius of the initialized packet, with named
budgets that retain it. Quantitative bounds must concern this radius,
rather than an arbitrary witness of a radius-existence theorem. -/

variable {M Rm Tc O}
  {C : CoefficientData period Tc O}
  (LM : Budget M 6 Rm)
  (L : Budget D τ hTau htT B LiftAxis 6)
  (NB : NormalBudget D 6 L.R)
  (BC : CoefficientBudget C) (δ) (ξ : U)

abbrev primaryRadiusBudget :=
  enlargeRadius L (max (wordRadius LiftAxis δ) $ max L.R $ primaryNeed L) $
    by simp

abbrev primaryRadiusNormal := NB.enlargeRadius (primaryRadiusBudget L δ).R
  $ le_max_of_le_right $ le_max_left _ _

def initializedRadius :=
  max (commonRadius LM (primaryRadiusBudget L δ) (primaryRadiusNormal L NB δ) BC)
    $ gradeRadius (le_max_of_le_right $ le_max_right ..)
      (primaryRadiusNormal L NB δ) $ terminalWordCost δ ξ

def initializedJoinedBudget :=
  (primaryRadiusBudget L δ).enlargeRadius (initializedRadius LM L NB BC δ ξ)
    $ le_max_of_le_left (commonRadius_bounds ..).1

theorem initializedPrimaryBudget : Budget
    $ initializedJoinedBudget LM L NB BC δ ξ :=
  (le_max_of_le_left (commonRadius_bounds ..).1).trans' $ le_max_of_le_right $ le_max_right ..
def initializedNormalBudget
:=
  (primaryRadiusNormal L NB δ).enlargeRadius (initializedRadius LM L NB BC δ ξ)
    $ le_max_of_le_left (commonRadius_bounds ..).1

def initializedMeanBudget
:=
  LM.enlargeRadius (initializedRadius LM L NB BC δ ξ) $ le_max_of_le_left (commonRadius_bounds ..).2.1

/-- All the actual constructed budgets use the named canonical radius.
The profile and every coefficient cost are unchanged by enlargement. -/
theorem initializedRadius_guards :
    GradeGuards
      (initializedJoinedBudget LM L NB BC δ ξ) (initializedNormalBudget LM L NB BC δ ξ) ∧
    GradeGuards (initializedMeanBudget LM L NB BC δ ξ) ∧
    GradeGuards
      (initializedPrimaryBudget LM L NB BC δ ξ) (initializedNormalBudget LM L NB BC δ ξ)
      (terminalWordCost δ ξ) ∧
    wordRadius LiftAxis δ ≤ initializedRadius LM L NB BC δ ξ ∧
    BC.termCost ≤ initializedRadius LM L NB BC δ ξ ∧
    sobolevCoefficientRadius LiftAxis BC.Rc ≤ initializedRadius LM L NB BC δ ξ := by
  have := commonRadius_bounds LM _ (primaryRadiusNormal L NB δ) BC
  casesm* _ ∧ _
  repeat' constructor
  all_goals solve_by_elim [wordCost_nonneg, mul_nonneg, norm_nonneg, zero_le_one, le_max_of_le_left, le_max_of_le_right, le_rfl, le_of_eq_of_le $ mul_one _]

end EulerPacketTerminalDatum

end

-- Merged_PacketBudgetTimeChange
/-! Time-endpoint equality transports the actual path norm and its profile without changing any bound. -/

namespace EulerPacketCylinderField

variable {T T'} (g : IccPath T ℝ)

def timeProfileChange (h : T = T') := h ▸ g


theorem Field.WordBound.normalized_changeTime {raw} {G : Field T raw}
    {q d R A} {hT} {g} {hg} (hG : WordBound (normalized G hT g hg) q R A d)
    (h : T = T') hT' {g'} hg' (he : timeProfileChange g h = g') :
    WordBound (normalized (changeTime G h) hT' g' hg') q R A d := by
  aesop

end EulerPacketCylinderField

namespace EulerPacketTimeProfile.Scales

-- Merged_PacketGevreyProfileChoice

variable {T T'} {g : IccPath T ℝ} (hg : ∀ t, 0 < g t) (h : T = T')
def ofTimeProfile {α : ℝ} (ha : 0 < α) : Scales $ EvolutionInterval T' :=
  let gf := α • timeProfileChange g h
  { growth := gf
    growth_pos t := mul_pos ha $ by
      subst_vars
      exact hg t
    H0 := max 1 ‖gf‖
    H0_one_le := by simp
    growth_le t := le_max_of_le_right $ gf.apply_le_norm t }

theorem ofTimeProfile_growth {α} (ha : 0 < α) :
    timeProfileChange (ofTimeProfile hg h ha).growth h.symm = α • g := by
  subst_vars
  rfl

theorem high_timeProfile_eq (S : Scales $ EvolutionInterval T)
    (h : T = T')  {g α}
    (hgrowth : timeProfileChange S.growth h = α • g)  p :
    timeProfileChange (high S p) h = (α*meanScale S.H0 p) • g := by
  subst_vars
  ext
  simp_all [timeProfileChange, highScale]
  ring

theorem gradeFactor_pos {K} [TopologicalSpace K] (S : Scales K)
     {α} (ha : 0 < α)  p : 0 < α*meanScale S.H0 p :=
  mul_pos ha $ pow_pos S.H0_pos _

-- Merged_PacketProfileEnvelope
/-! The actual grade scale is controlled by the source bound on `alpha*g`.
No reciprocal of alpha or extremum ratio of g enters this estimate. -/

theorem ofTimeProfile_H0_le {α} (ha : 0 < α)
     {B} (hB : 1 ≤ B) (hbound : ∀ t, α*g t ≤ B) :
    (ofTimeProfile hg h ha).H0 ≤ B := by
  subst_vars
  simp_all [ofTimeProfile, norm_le, le_trans zero_le_one hB, abs_of_pos, timeProfileChange]

end EulerPacketTimeProfile.Scales

-- Merged_PacketProfileBudgetTimeChange
/-! Profile budgets and their actual path witnesses transport across equal time endpoints. -/

end

open EulerLpSmoothCoefficientProduct EulerMeanSobolevBoundedField EulerPacketTerminalDatum Filter Finset Real

-- Merged_NonnegativeLogConvex

/-! Products of intermediate entries of a nonnegative log-convex
sequence are bounded by the corresponding endpoint product.  The
proof also covers zero entries and uses no logarithm or division. -/

theorem EulerNonnegativeLogConvex.between (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n)
  (hc : ∀ n, (x $ n+1)^2 ≤ x n*x (n+2)) s a b (hsa : s ≤ a) (hab : a ≤ b) :
    x a*x b ≤ x s*x (a+b-s) := by
  induction hsa generalizing b
  simp
  rename_i a _ ih
  rw [Nat.succ_add]
  apply (ih (b+1) $ by omega).trans'
  induction hab
  linarith [hc a]
  rename_i b _ ih
  nlinarith [mul_le_mul_of_nonneg_left (hc b) $ hx a.succ, mul_le_mul_of_nonneg_right ih $ hx $ b+2, mul_nonneg (hx a) $ hx $ b+2, hx a.succ]

-- Merged_PacketFiniteProfileFields
namespace EulerPacketCylinderField

/-! The literal finite packet and its genuine time derivative are actual cylinder fields. -/



variable {T : ℝ}



def fixedVelocityGradeCost {A} [Semiring A] (R H : A) n :=
  3*H^(2*n)*((4*R)^(highShift n)*((highShift n).factorial : A)^2)

theorem fixedVelocityGradeCost_nonneg (R H : ℝ) (hR : 0 ≤ R) n :
    0 ≤ fixedVelocityGradeCost R H n := by
  rw [fixedVelocityGradeCost, pow_mul]
  positivity

namespace Field

variable {raw} {G : Field T raw}
  {q n R H} (hG : WordBound G q R (3*H^(2*n)) $ highShift n)
include hG
theorem WordBound.fixed_velocity_grade
    (hR : 0 ≤ R) (hH : 0 ≤ H) :
    WordBound G q (4*R) (fixedVelocityGradeCost R H n) 0 := by
  intro j
  grw [hG j, majorant_coarse_split R hR, ← mul_assoc]
  rfl

theorem WordBound.coarse_velocity_grade
    (hR : 1 ≤ R) (hH : 1 ≤ H) C (hC : 1 ≤ C) N (hN : 1 ≤ N)
    (hn : n ≤ 2*N+2) : WordBound G q (4*R) (tailBase R H C N^(n+1)) 0 :=
  (hG.coarse_grade hR (by positivity) N n hN hn $ by
      unfold highShift
      omega).mono_amplitude (by linarith) $ le_trans (by
    unfold gradeBase
    gcongr
    push_cast
    ring_nf
    nlinarith
    omega) $ tailBase_absorption R H C (by linarith) N n

end Field

-- Merged_PacketFiniteParity

/-! Actual finite packet velocities and residual tails preserve the joint
odd parity of the constructed profiles. -/

theorem JointOdd.smul {f} (hf : JointOdd T f) (c : ℝ) : JointOdd T $ c • f := by simp_all

variable {O a}

theorem ProfileParity.velocity_odd {N} (H : ∀ i ≤ N, ProfileParity T $ a i) κ : JointOdd T $ fieldSum (N+1) κ $ assembledVelocity N a := by
  intro s x θ
  simp [fieldSum, evaluate, ← sum_neg_distrib]
  congr
  ext
  unfold assembledVelocity assemble shiftUp truncate
  repeat' split
  all_goals simp_all [high, mean, corrector]
  all_goals abel

theorem ProfileRegularity.residualTail_odd {N S} (hT : 0 < T)
  (G : ∀ i ≤ N, ProfileRegularity T hT.le S $ a i)
  (H : ∀ i ≤ N, ProfileParity T $ a i) (C : CoefficientData period T O)
  (E : CoefficientEven T O) (ha : a 0 = 0) {κ : ℝ} :
    JointOdd T fun z ↦ ∑ n ∈ Ico (N+1) (2*N+3), κ^n • recursiveGrade O N a z n := by
  intro t x θ
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intros
  simp_all [recursiveGrade_tail, known_odd hT C (G · ∘ Nat.le_of_lt_succ)]
  split_ifs
  all_goals abel

end EulerPacketCylinderField
-- Merged_PacketFiniteProfileBounds

-- Merged_PacketFiniteCoarseBounds

-- Merged_PacketCorrectionConstants
namespace EulerPacketCorrectionConstants


def velocity {A} [Semiring A] (R H C : A) :=
  C*(fixedVelocityGradeCost R H 1+fixedVelocityGradeCost R H 2+1)

variable (R H C : ℝ)
def normal := C*(fixedVelocityGradeCost R H 2+2)

def drift := 2*(3*velocity R H C+normal R H C)

variable {R C} (hR : 0 ≤ R) (hC : 0 ≤ C)
include hR hC
theorem velocity_nonneg :
    0 ≤ velocity R H C := by
  unfold velocity fixedVelocityGradeCost
  norm_num
  positivity

theorem normal_nonneg :
    0 ≤ normal R H C := by
  unfold normal fixedVelocityGradeCost
  norm_num
  positivity

theorem drift_nonneg :
    0 ≤ drift R H C := by
  unfold drift velocity normal fixedVelocityGradeCost
  norm_num
  positivity

end EulerPacketCorrectionConstants

-- Merged_PacketCorrectionScalar
namespace EulerPacketCorrectionScalar
/-! Explicit scalar choices for the actual drift-aware correction budget.
The error target is exp(-sqrt X), with X=k^ϑ in the source construction. -/

def delta X  := exp $ -sqrt X

def initialRadius (R M Rc : ℝ) := 1/(1+8*R+4*M*Rc+Rc)

theorem delta_pos  X : 0 < delta X := exp_pos _

theorem delta_le_one  X : delta X ≤ 1 :=
  by simp [delta]

/-- One polynomial inverse radius meets both packet-series and pressure-
inverse absorption requirements. -/
theorem initialRadius_bounds {R M Rc} (hR : 0 ≤ R) (hM : 0 ≤ M) (hRc : 0 ≤ Rc) :
    0 < initialRadius R M Rc ∧ initialRadius R M Rc*(4*R) ≤ 1/2 ∧
      4*M*(initialRadius R M Rc*Rc) ≤ 1 ∧ initialRadius R M Rc*Rc ≤ 1 := by
  unfold initialRadius
  and_intros
  all_goals
    field_simp
    nlinarith

end EulerPacketCorrectionScalar

-- Merged_PacketFiniteVelocityBounds

-- Merged_PacketRadiusCostPolynomial
namespace EulerParameterWordGevrey

attribute [local gcongr] sobolevCoefficientAmplitude_mono_all sobolevInverseCost_mono
theorem inverseBlockCost_mono_all q
    {I R C D I' R' C' D'} : 0 ≤ I → 0 ≤ R → 0 ≤ C → 0 ≤ D →
    I ≤ I' → R ≤ R' → C ≤ C' → D ≤ D' →
    inverseBlockCost ι q I R C D ≤ inverseBlockCost ι q I' R' C' D' := by
  intro hI hR hC
  intros
  have := sobolevCoefficientAmplitude_nonneg (ι := ι) q R C hR hC
  unfold inverseBlockCost
  gcongr
  apply sobolevInverseCost_nonneg
  linarith
  exact le_trans this $ by gcongr

end EulerParameterWordGevrey

namespace EulerPacketRadiusPolynomial
open Polynomial

/-! The same cost formulas give real bounds and their polynomial certificates. -/
variable {A} [CommSemiring A] (W : A)
def inverseEnvelope := 2*(1+2*W^5+2*W^2)^2
def formEnvelope := 36*W^2*(1+W)
def jetEnvelope := 64+40*W^2

variable [Algebra ℝ A]

def inverseBlockAt (I r c d : A) :=
  1+sobolevInverseCost I (coeffAt r c) 6*(coeffAt r c+d)

def endpointEnvelope := 6*coeffAt W W*W

def weakEnvelope :=
  inverseBlockAt (inverseEnvelope W) W (formEnvelope W) $ 3*coeffAt W (2*W)*endpointEnvelope W

def strongEnvelope :=
  inverseBlockAt W W (3*W^2) $ 3*coeffAt W W*(endpointEnvelope W+6*coeffAt W W*(2*W+2))

def forwardEnvelope := inverseBlockAt 1 (4*W) (1+36*W^4) $ W*(2*W+2)

def requiredEnvelope :=
  W+16*jetEnvelope W+2*(weakEnvelope W+strongEnvelope W)*(16*W+1)+
    2*forwardEnvelope W*(64*W+1)

def physicalEnvelope :=
  let a := coeffAt (4*W) W
  3*a+3*a*(3*coeffAt (4*W) (18*W^3)+3*coeffAt (4*W) (3*W^2))

def commonEnvelope :=
  let a := 3*coeffAt W W
  a*(2*W+2)+a+(a*(2*W+2)+a+physicalEnvelope W)

def normalEnvelope := coeffAt (5*W+1) $ 1+W+6*W^2+729*W^6

def pressureEnvelope :=
  3*coeffAt (4*W) (3*W^2)*(1+6*coeffAt (4*W) W*commonEnvelope W)

def gradeEnvelope :=
  let p := algebraMap ℝ A period
  commonEnvelope W+135*(normalEnvelope W)^2*(p*commonEnvelope W)+3*p*pressureEnvelope W

def meanEnvelope :=
  let a := coeffAt W W
  3*a*(W+2)+3*(a*(W+2)+a)+3*a*(W+3*a+6*a*(W+2))

def terminalEnvelope :=
  coeffAt (jetEnvelope W) (algebraMap ℝ A (300*(9/rawBump 0)^3*terminalMass)*W^2)*W

def radiusEnvelope :=
  18*W+2*requiredEnvelope W+meanEnvelope W+gradeEnvelope W*(1+terminalEnvelope W)

def radiusPolynomial := radiusEnvelope (X : Polynomial ℝ)

theorem radiusPolynomial_eval W : radiusPolynomial.eval W = radiusEnvelope W := by
  unfold radiusPolynomial radiusEnvelope requiredEnvelope weakEnvelope strongEnvelope forwardEnvelope inverseBlockAt inverseEnvelope formEnvelope endpointEnvelope meanEnvelope gradeEnvelope pressureEnvelope commonEnvelope physicalEnvelope normalEnvelope terminalEnvelope jetEnvelope coeffAt
  simp [sobolevInverseCost, eval_finsetSum]

-- Merged_PacketInitializedRadiusPolynomial
/-! A uniform polynomial bound for the actual initialized common radius.
Primitive scalar bounds are stated explicitly, including the original
source radii; later source constructors discharge them polynomially. -/

open EulerPacketCommonRadius EulerPacketParentTransverseCosts EulerMeanPacketProvider EulerTransversePacketPrimary EulerTransverseFixedSobolev EulerTransverseGevreyInverse EulerTransverseCoefficientGevrey EulerFixedEvolutionSobolev EulerCylinderDirichlet.Coefficients EulerSourceCylinderTimeBounds EulerSourceNormalResidualBounds
attribute [local gcongr] sobolevCoefficientAmplitude_mono_all inverseBlockCost_mono_all sobolevInverseCost_mono
section

attribute [local simp] coeff sobolevCoefficientAmplitude sobolevCoefficientRadius

theorem coefficientRadius_eq  R : sobolevCoefficientRadius LiftAxis R=16*R := by
  norm_num
  ring

theorem common_cost_le {R I C C' F X W}
    (hR : 0 ≤ R) (hI : 0 ≤ I) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hX : 0 ≤ X) (hRW : R ≤ W) (hIW : I ≤ W) (hCW : C ≤ W) (hC'W : C' ≤ W)
    (hF1 : F ≤ 1) (hXW : X ≤ 2*W+2) :
    let a := 3*coeff R C
    a*X+a+(3*coeff R C'*X+a+physicalCost LiftAxis 6 I C C' F 1) ≤ commonEnvelope W := by
  have := le_trans hI hIW
  unfold commonEnvelope physicalEnvelope physicalCost coordinateCost forcingCost
  simp [pow_succ, ← mul_assoc]
  grw [hF1]
  simp
  gcongr

variable {D : Data U}
section
variable {qR : ℝ} (N : NormalBudget D 6 qR) (W : ℝ) (hW : 0 ≤ W)
include hW
theorem weakEnvelope_nonneg : 0 ≤ weakEnvelope W := by
  unfold weakEnvelope inverseEnvelope formEnvelope endpointEnvelope inverseBlockAt
  simp [sobolevInverseCost]
  positivity

theorem strongEnvelope_nonneg : 0 ≤ strongEnvelope W := by
  unfold strongEnvelope endpointEnvelope inverseBlockAt
  simp [sobolevInverseCost]
  positivity

theorem forwardEnvelope_nonneg : 0 ≤ forwardEnvelope W := by
  unfold forwardEnvelope inverseBlockAt
  simp [sobolevInverseCost]
  positivity

theorem requiredEnvelope_nonneg : 0 ≤ requiredEnvelope W := by
  unfold requiredEnvelope jetEnvelope
  positivity [weakEnvelope_nonneg W hW, strongEnvelope_nonneg W hW, forwardEnvelope_nonneg W hW]

theorem gradeEnvelope_nonneg : 0 ≤ gradeEnvelope W := by
  unfold gradeEnvelope pressureEnvelope commonEnvelope physicalEnvelope
  have := period_pos.out
  simp
  positivity

theorem meanEnvelope_nonneg : 0 ≤ meanEnvelope W := by
  unfold meanEnvelope
  simp
  positivity

theorem terminalEnvelope_nonneg : 0 ≤ terminalEnvelope W := by
  unfold terminalEnvelope jetEnvelope
  simp
  positivity [rawBump_pos_zero, terminalMass_nonneg]

variable (hNR : N.Rc ≤ W) (hNC : N.C ≤ W) (hNI : N.Ri ≤ W)
include hNR hNC hNI
theorem normal_block_le :
    N.blockAmplitude ≤ normalEnvelope W := by
  have := N.C_nonneg
  have := N.Ri_nonneg
  refine sobolevCoefficientAmplitude_mono_all 6 N.coefficient_bounds.1 N.coefficient_bounds.2.1 (add_le_add_left ?_ _) ?_
  linarith
  unfold NormalBudget.coefficientAmplitude Data.correctorCoefficientAmplitude
  grw [hNC, hNI, hNC]
  linarith

theorem wave_bounds {a f}
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hb : a ≤ commonEnvelope W) (hf' : f ≤ 1) :
    a+135*N.blockAmplitude^2*(period*a)+3*wavePressure N f a ≤
      gradeEnvelope W ∧
    ∀ {R' c}, qR ≤ R' → 0 ≤ R' → 0 ≤ c →
      scaledWaveRadius c qR a N.blockAmplitude (wavePressure N f a) ≤ R'+gradeEnvelope W*c := by
  rcases period_pos.out with hP
  have := N.blockAmplitude_nonneg
  refine (fun h ↦ ⟨h, fun hR hR' hc ↦ ?_⟩) ?_
  have := N.Ri_nonneg
  have := N.C_nonneg
  have := normal_block_le N W hW hNR hNC hNI
  unfold gradeEnvelope wavePressure pressureCost pressureEnvelope
  simp [sq W, ← mul_assoc]
  gcongr
  simp
  and_intros
  all_goals nlinarith [mul_nonneg (mul_nonneg ha hc) hP.le, wavePressure_nonneg N hf ha]
end

variable {M R Rm Tc O}
  {C : CoefficientData period Tc O}
  (LM : Budget M 6 Rm) (NB : NormalBudget D 6 R)
  (BC : CoefficientBudget C) (δ) (ξ : U)

/-- The source bounds used before choosing a canonical radius, independent of
whether the linear source has a history interval. -/
structure CommonPrimitives (r c c1 ri W : ℝ) : Prop where
  one : 1 ≤ W
  total_time : D.T ≤ 1
  mean_time : M.T ≤ 1
  mean_inverse_time : M.T⁻¹ ≤ W
  original_linear : R ≤ W
  original_mean : Rm ≤ W
  linear_radius : r ≤ W
  linear_frame : c ≤ W
  linear_first : c1 ≤ W
  linear_inverse : ri ≤ W
  normal_radius : NB.Rc ≤ W
  normal_amplitude : NB.C ≤ W
  normal_inverse : NB.Ri ≤ W
  mean_radius : LM.Rc ≤ W
  mean_frame : LM.CF ≤ W
  mean_first : LM.CF₁ ≤ W
  mean_forcing : LM.Cf ≤ W
  coefficient_radius : BC.Rc ≤ W
  coefficient_cost : BC.termCost ≤ W
  delta_inverse : δ⁻¹ ≤ W
  terminal : norm ξ ≤ W

variable {LM NB BC δ ξ} {r c c1 ri X Y : ℝ} (H : CommonPrimitives LM NB BC δ ξ r c c1 ri X)
include H
theorem CommonPrimitives.mono (hXY : X ≤ Y) :
    CommonPrimitives LM NB BC δ ξ r c c1 ri Y := by
  cases H
  constructor
  all_goals linarith

open EulerMeanPacketProvider.Budget EulerMeanPacketProvider.SobolevData in
theorem CommonPrimitives.cost_bounds (hd : 0 < δ) :
    LM.velocityCost+LM.derivativeCost+LM.pressureGradientCost ≤ meanEnvelope X ∧
      jetRadius δ ≤ jetEnvelope X ∧ terminalWordCost δ ξ ≤ terminalEnvelope X := by
  have := traceCost_le M.T_pos H.mean_time H.mean_inverse_time
  cases H
  rename_i hi _
  have hj : jetRadius δ ≤ jetEnvelope X := by
    rw [jetRadius, jetEnvelope, ← inv_pow]
    gcongr
  constructor
  have := traceCost_nonneg _ M.T_nn
  rcases LM with ⟨⟨⟩⟩
  unfold velocityCost EulerMeanPacketProvider.Budget.derivativeCost pressureGradientCost velocityAmplitude derivativeAmplitude pressureAmplitude meanEnvelope
  simp
  gcongr
  use hj
  have := rawBump_pos_zero
  have := terminalMass_nonneg
  unfold terminalWordCost terminalEnvelope
  simp [-sobolevCoefficientAmplitude]
  gcongr
  all_goals first
    | exact sobolevCoefficientAmplitude_nonneg _ _ _ (le_trans (jetRadius_nonneg δ) hj) $ by positivity
    | apply sobolevCoefficientAmplitude_mono_all 6 (jetRadius_nonneg δ)
        (mul_nonneg (scalarJetCost_nonneg δ) terminalMass_nonneg) hj
      unfold scalarJetCost
      grw [← inv_pow, hi]
      linarith

end

variable [CompleteSpace U]
  {D : Data U} {τ hTau htT} {B : InitialHistory D hTau htT}
  {M Rm Tc O}
  {C : CoefficientData period Tc O}
  (LM : Budget M 6 Rm)
  (L : Budget D τ hTau htT B LiftAxis 6)
  (NB : NormalBudget D 6 L.R)
  (BC : CoefficientBudget C) (δ) (ξ : U)

structure RadiusPrimitives (W : ℝ) : Prop
    extends CommonPrimitives LM NB BC δ ξ L.Rc L.C₀ L.C₁ L.Ri W where
  history_inverse_time : τ⁻¹ ≤ W
  history_gram : (D.initial hTau htT.le).frameLower⁻¹ ≤ W
  joined_curvature : L.CH ≤ W
  joined_propagator : L.C ≤ W

open EulerTransversePacketJoin.Budget in
theorem initializedRadius_le_envelope  W (hd' : 0 < δ)
    (H : RadiusPrimitives LM L NB BC δ ξ W) :
    initializedRadius LM L NB BC δ ξ ≤ radiusEnvelope W := by
  rcases H.cost_bounds hd' with ⟨_, hj, hterminal⟩
  rcases H with ⟨⟨h1⟩, hT, hg, hCH⟩
  rename_i hC0W hC1W _ hNR hNC hNI _ _ _ _ _ _ _ _
  refine (fun hW0 _ _ hC1 _ _ ht _ _ _ ↦ ?_) (le_trans zero_le_one h1) L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.CH_nonneg L.C_nonneg L.history_length (D.initial hTau htT.le).frameLower_pos (traceCost_nonneg τ hTau.le) (inverseRadius_bounds (EulerTransversePacketProvider.Data.frameLower_pos _) L.Rc_nonneg L.forward_inverse).1
  have := traceCost_le hTau ht hT
  let P := primaryRadiusBudget L δ
  have hLp : P.R ≤ requiredEnvelope W := by
    rcases weakEnvelope_nonneg W hW0 with hw
    rcases strongEnvelope_nonneg W hW0 with hs
    rcases forwardEnvelope_nonneg W hW0 with hf
    rcases two_mul W ▸ add_le_add ((mul_le_of_le_one_left hC1 ht).trans hC1W) hC0W with h2
    have := (mul_le_of_le_one_left (by positivity) ht).trans h2
    let s := 2*strongEnvelope W*(16*W+1)
    refine max_le ?_ $ max_le ?_ $ le_trans (show primaryNeed L ≤ max (2*weakEnvelope W*(16*W+1))
        (max s $ max s $ 2*forwardEnvelope W*(16*(4*W)+1)) by
      unfold s primaryNeed blockCost gramBlockCost weakEnvelope strongEnvelope inverseCost formCost forcingBlockAmplitude
        accelerationBlockAmplitude EulerTransverseCoefficientGevrey.derivativeCost endpointForcingCost endpointEnvelope
      simp only [coefficientRadius_eq, inverseBlockAt, coeffAt_real, ← inverseBlockCost.eq_def, coeff]
      gcongr
      any_goals
        unfold sobolevCoefficientAmplitude sobolevCoefficientRadius
        positivity
      unfold transportCeiling inverseEnvelope
      grw [hg, hC0W, hC1W, ht]
      swap
      unfold formEnvelope
      grw [h2, ht, hCH]
      any_goals linarith
      unfold forwardSobolevCost forwardSobolevAmplitude frozenAmplitude forwardEnvelope
      simp
      rw [show 36*W^4 = 2*W*1*(18*W*W*W) by ring]
      apply inverseBlockCost_mono_all
      any_goals positivity
      all_goals first | gcongr ?_ * ?_ | gcongr
      all_goals linarith) ?_
    all_goals
      simp only [requiredEnvelope, wordRadius, coefficientRadius_eq, max_le_iff]
      and_intros
      all_goals linarith [mul_nonneg hw hW0, mul_nonneg hs hW0, mul_nonneg hf hW0, jetRadius_nonneg δ]
  let N := primaryRadiusNormal L NB δ
  rcases gradeEnvelope_nonneg W hW0 with hG0
  rcases requiredEnvelope_nonneg W hW0 with hreq
  unfold radiusEnvelope
  apply max_le
  unfold commonRadius baseRadius pressureAmplitude
  rw [coefficientRadius_eq]
  linarith [(wave_bounds N W hW0 hNR hNC hNI P.commonCost_nonneg
      zero_le_one (by apply common_cost_le <;> first | assumption | positivity | linarith) le_rfl).1,
    mul_nonneg hG0 $ terminalEnvelope_nonneg W hW0]
  apply le_trans $ (wave_bounds N W hW0 hNR hNC hNI (EulerTransversePacketPrimary.Budget.commonCost_nonneg _) le_rfl
    (by apply common_cost_le <;> first | assumption | positivity | linarith)
    zero_le_one).2 hLp hreq $ mul_nonneg (wordCost_nonneg _ _) $ norm_nonneg _
  linarith [mul_le_mul_of_nonneg_left hterminal hG0, meanEnvelope_nonneg W hW0]

end EulerPacketRadiusPolynomial

-- Merged_PacketSourceFrequency
namespace EulerPacketSourceFrequency

open Nat EulerPacketCorrectionScalar

def theta : ℝ := 1/1000000
variable (k : ℝ)
def expansion := k^theta
def truncation := floor $ expansion k
def smallPower := k^(theta/100)

theorem truncation_bounds (hk : 1 ≤ k) :
    1 ≤ truncation k ∧ expansion k-1 ≤ truncation k ∧
      truncation k ≤ expansion k :=
  have hx := one_le_rpow hk $ by
    unfold theta
    positivity
  ⟨floor_pos.2 hx,le_of_lt $ sub_one_lt_floor _,floor_le $ le_trans zero_le_one hx⟩
theorem tailBase_frequency {R H C} k (hC : 0 ≤ C) (hk : 1 ≤ k)
    (hc : tailPolynomialConstant R H C ≤ smallPower k) :
    tailBase R H C (truncation k) ≤ k^(1/100 : ℝ) := by
  rcases truncation_bounds k hk with ⟨h1, -, h3⟩
  have hn : (1 : ℝ) ≤ truncation k := mod_cast h1
  trans tailPolynomialConstant R H C*truncation k^222
  trans (1+163*C)*truncation k^2*H^2*gradeBase R (truncation k)
  unfold tailBase gradeBase
  gcongr
  push_cast
  nlinarith [mul_nonneg hC $ sub_nonneg_of_le hn]
  unfold gradeBase tailPolynomialConstant
  nlinarith
  grw [hc, smallPower, h3, expansion, ← rpow_mul_natCast, ← rpow_add]
  gcongr
  norm_num [theta]
  all_goals positivity

-- Merged_PacketCorrectionRapidDecay

/-! The actual correction target absorbs every fixed power of the frequency. -/

-- Merged_PacketLiftedSmallness

/-! The literal correction target and a fixed inverse-frequency packet
amplitude give the small lifted velocity required by the finite flow
bootstrap. All source constants remain fixed as frequency increases. -/

def liftedAmplitude C E k := C/k + E*delta (expansion k)
end EulerPacketSourceFrequency

open EulerPacketFiniteFrequency in
theorem EulerPacketCylinderField.Field.wordBound_evaluateRemainder {T} {N R H C k} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hH : 1 ≤ H) (hC : 1 ≤ C) (hk : 4 ≤ k)
    (hbase : tailBase R H C N ≤ k^(1/100 : ℝ))
    {f : ℕ → VectorField} (G : ∀ i, Field T $ f i)
    (hzero : ∀ (t : EvolutionInterval T) x θ, f 0 (t,x,θ) = 0)
    (hG : ∀ i, WordBound (G i) 6 R (3*H^(2*i)) (highShift i)) :
    WordBound (evaluateRemainder (N+1) le_add_self k⁻¹ f G) 6 (4*R)
      ((fixedVelocityGradeCost R H 2+2)/k^2) 0 := by
  rcases tailBase_nonneg R H C (by linarith) N with hB
  refine WordBound.mono_amplitude (wordBound_evaluate_low_high hN _ ?_ hB
    (div_eq_inv_mul _ k ▸ grade_ratio_le_half k _ hk hbase) _ _ ?_ hzero (wordBound_zero _ _ _)
    ((hG 2).fixed_velocity_grade ?_ ?_)
    fun n _ _ ↦ ((hG n).coarse_velocity_grade hR hH C hC N hN $ by omega).of_raw_eq fun _ _ _ ↦ ite_eq_right $ by omega) ?_ ?_
  any_goals positivity
  simpa using remainder_low_high_le k _ _ (by linarith) $
    fourth_power_le_frequency k _ (by linarith) hB hbase

-- Merged_PacketSourceRadiusPolynomial
namespace EulerPacketSourceRadius

open EulerPacketParentMeanBudget EulerPacketRadiusPolynomial EulerMeanBoundary EulerPacketParentTransverseCosts EulerTransverseCoefficientGevrey EulerTransverseFixedSobolev

attribute [local gcongr] sobolevCoefficientAmplitude_mono_all inverseBlockCost_mono_all

variable {A} [CommSemiring A] [Algebra ℝ A] (W : A)

def forcingEnvelope := 3*coeffAt W (2*W)
def accelerationEnvelope := 3*coeffAt W W*(1+6*coeffAt W W*(W+2))
def operatorEnvelope := 36*W^2*(1+2*W+W*algebraMap ℝ A scaledBoundaryOperatorAmplitude)
def projectedEnvelope := 3*coeffAt (4*W) (3*W^2)

def primitiveLift :=
  1+(W+2)+formEnvelope W+forcingEnvelope W+3*W^2+accelerationEnvelope W+
    operatorEnvelope W+projectedEnvelope W

def sourceRadiusEnvelope :=
  let V := primitiveLift W
  1+V+6*weakEnvelope V*(16*V+1)+64*V+2*forwardEnvelope V*(64*V+1)

variable (W : ℝ)
section
variable (hW : 0 ≤ W)
include hW
theorem primitiveLift_bounds :
    1 ≤ primitiveLift W ∧ W+2 ≤ primitiveLift W ∧
    formEnvelope W ≤ primitiveLift W ∧ forcingEnvelope W ≤ primitiveLift W ∧
    3*W^2 ≤ primitiveLift W ∧ accelerationEnvelope W ≤ primitiveLift W ∧
    operatorEnvelope W ≤ primitiveLift W ∧ projectedEnvelope W ≤ primitiveLift W := by
  unfold primitiveLift formEnvelope forcingEnvelope accelerationEnvelope operatorEnvelope projectedEnvelope coeffAt scaledBoundaryOperatorAmplitude
  and_intros
  all_goals
    apply le_of_sub_nonneg
    ring_nf
    positivity

theorem le_sourceRadiusEnvelope : W ≤ sourceRadiusEnvelope W := by
  rcases primitiveLift_bounds W hW with ⟨hv, hw, -⟩
  simp [sourceRadiusEnvelope]
  nlinarith [weakEnvelope_nonneg _ $ by linarith, forwardEnvelope_nonneg _ $ by linarith]

end

theorem forward_cost_le {T Ti R C C1 Cp W} (hW : 1 ≤ W)
    (hT : 0 ≤ T) (hT1 : T ≤ 1) (hTi : 0 ≤ Ti) (hTiW : Ti ≤ W)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hCW : C ≤ W) (hC1 : 0 ≤ C1) (hC1W : C1 ≤ W)
    (hCp : 0 ≤ Cp) (hCpW : Cp ≤ W) (hRi : inverseRadius R C ≤ W) :
    forwardCost 6 T Ti R C C1 Cp ≤ forwardEnvelope (primitiveLift W) := by
  have := primitiveLift_bounds W $ by linarith
  casesm* _ ∧ _
  have := inverseRadius_nonneg R C hR
  obtain ⟨⟩ : forcingCost LiftAxis 6 (inverseRadius R C) C ∈ Icc 0 (projectedEnvelope W) := by
    unfold EulerSourceCylinderForwardSobolev.forcingCost projectedEnvelope
    simp
    constructor
    apply sobolevCoefficientAmplitude_nonneg
    any_goals apply sobolevCoefficientAmplitude_mono_all
    all_goals nlinarith
  set V := primitiveLift W
  rw [forwardCost, forwardSobolevCost, add_assoc]
  apply inverseBlockCost_mono_all
  any_goals unfold frozenAmplitude
  any_goals positivity
  any_goals linarith
  grw +useKAbstract [hCpW, hT1, hRi, hCW, hC1W, show W ≤ V by linarith]
  linarith
  grw [hT1]
  nlinarith

variable (T S Ti R C C1 C2 Cp L W : ℝ) (hW : 1 ≤ W)
    (hT0 : 0 ≤ T) (hT : T ≤ 1) (hS0 : 0 ≤ S) (hS : S ≤ 1)
    (hTi0 : 0 ≤ Ti) (hTi : Ti ≤ W) (hR0 : 0 ≤ R) (hR : R ≤ W)
    (hC0 : 0 ≤ C) (hC : C ≤ W) (hC10 : 0 ≤ C1) (hC1 : C1 ≤ W)
    (hC20 : 0 ≤ C2) (hCp0 : 0 ≤ Cp) (hCp : Cp ≤ W) (hL0 : 0 ≤ L) (hL : L ≤ W)
    (hH : 27*C^2*C2 ≤ W)
    (hI : inverseEnvelope C C1 ≤ W)
    (hGram : gramInverseEnvelope C ≤ W)
    (hRi : inverseRadius R C ≤ W)
include hW hT0 hT hTi0 hTi hR0 hR hC0 hC hC10 hC1 hI hGram

theorem scalar_le Cc : 0 ≤ Cc → Cc ≤ primitiveLift W →
    historyRadius 6 Ti R C C1 (inverseBlockCost LiftAxis 6 (inverseEnvelope C C1) R Cc $ forcingBlockAmplitude LiftAxis 6 T R C C1 1) ≤ 1+2*(weakEnvelope (primitiveLift W)+weakEnvelope (primitiveLift W)+weakEnvelope (primitiveLift W))*(16*primitiveLift W+1) := by
  intro hCc0 hCc
  rcases primitiveLift_bounds W $ by linarith with ⟨hV, hb1, -, hb3, hb4, hb5, -⟩
  set V := primitiveLift W
  rcases le_trans zero_le_one hV with hv0
  have := weakEnvelope_nonneg _ hv0
  have hw : inverseBlockCost LiftAxis 6 V V V V ≤ weakEnvelope V := by
    change _ ≤ inverseBlockCost LiftAxis 6 _ _ _ _
    simp [EulerPacketRadiusPolynomial.inverseEnvelope, formEnvelope, endpointEnvelope, sobolevCoefficientAmplitude, coefficientRadius_eq, sum_range_succ]
    gcongr
    any_goals nlinarith [pow_nonneg hv0 5]
    exact (le_self_pow₀ hV three_ne_zero).trans (sub_nonneg.1 $ by
      ring_nf
      positivity)
  unfold historyRadius
  rw [coefficientRadius_eq]
  gcongr
  refine le_trans (inverseBlockCost_mono_all 6 ?_ hR0 hCc0 ?_ ?_ ?_ hCc $ le_trans ?_ hb3) hw
  any_goals refine le_trans (inverseBlockCost_mono_all 6 (sq_nonneg _) hR0 ?_ ?_ ?_ ?_ (by nlinarith) $ le_trans ?_ hb5) hw
  any_goals linarith
  all_goals simp [EulerPacketParentMeanCoercivity.inverseEnvelope, forcingEnvelope, forcingBlockAmplitude, derivativeCost, accelerationBlockAmplitude, accelerationEnvelope, sobolevCoefficientAmplitude, sobolevCoefficientRadius, -mul_one]
  any_goals positivity
  grw +useKAbstract [hT, hC1, hC, hR]
  linarith
  all_goals gcongr
  linarith

include hS0 hS hC20 hCp0 hCp hH hRi in
theorem joined_radius_le :
    radius 6 T S Ti R C C1 C2 Cp ≤ sourceRadiusEnvelope W := by
  rcases primitiveLift_bounds W $ by linarith with h
  have := inverseRadius_nonneg R C hR0
  unfold EulerPacketParentTransverseCosts.radius historyCost
  simp [coefficientRadius_eq, sourceRadiusEnvelope]
  grw [scalar_le .., forward_cost_le ..]
  any_goals assumption
  nlinarith [forwardEnvelope_nonneg _ $ le_trans zero_le_one h.1]
  all_goals unfold formCost derivativeCost curvatureAmplitude
  positivity
  unfold formEnvelope at h
  grw [hH, hT, hT, hC1, hC]
  linarith

include hC20 hL0 hL hH in
theorem mean_radius_le :
    EulerPacketParentMeanBudget.radius 6 T Ti R C C1 C2 L ≤ sourceRadiusEnvelope W := by
  rcases primitiveLift_bounds W $ by linarith with h
  apply le_trans' ?_ $ scalar_le ..
  any_goals assumption
  simp [sourceRadiusEnvelope]
  nlinarith [forwardEnvelope_nonneg _ $ le_trans zero_le_one h.1]
  all_goals unfold operatorAmplitude curvatureAmplitude scaledBoundaryOperatorAmplitude
  positivity
  grw +useKAbstract [abs_of_nonneg hL0, hH, hT, hC1, hC, hL]
  simp [operatorEnvelope, scaledBoundaryOperatorAmplitude] at h
  nlinarith

end EulerPacketSourceRadius

section
open EulerPacketParentNormalBudget Polynomial

variable {A} [CommSemiring A]
namespace EulerParentCoefficientPolynomial


def leafTerms (K e : A) : Fin 11 → A :=
  let R := 1024+4*K
  let G := e*K^2
  let F := 1+G
  let H := 27*F^2*G
  let B := 9*F^2+H
  let I := 2*(1+(1+F)^2*(3*B^2+2))*(R+1)
  let N := 16*(R+4*I+1)
  let cg := (3*F^2+1)^2
  let J := 2*(1+cg*(3*F^2+2))*(R+1)
  let v := 1+(2*cg^2*F^2*G+cg*G)+cg*F
  ![1,R,G,F,H,B,I,N,cg,J,2*v^2]

def leafEnvelope [Algebra ℝ A] K :=
  ∑ i, leafTerms K (algebraMap ℝ A embeddingCost) i

theorem leafEnvelope_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    leafEnvelope a ≤ leafEnvelope b := by
  have := embeddingCost_nonneg
  simp [leafEnvelope, Fin.sum_univ_succ, leafTerms]
  gcongr

theorem leaf_bounds K (hK : 0 ≤ K) :
    let L := leafEnvelope K
    let R := coefficientRadius K
    let F := frameAmplitude K
    let G := gradientAmplitude K
    1 ≤ L ∧ R ≤ L ∧ G ≤ L ∧ F ≤ L ∧ 27*F^2*G ≤ L ∧
    amplitude F G ≤ L ∧ inverseRadius R F G ≤ L ∧ radius R F G ≤ L ∧
    gramInverseEnvelope F ≤ L ∧
    EulerPacketParentTransverseCosts.inverseRadius R F ≤ L ∧ inverseEnvelope F G ≤ L := by
  have := embeddingCost_nonneg
  have hb i := single_le_sum (f := leafTerms K embeddingCost) (by
      intro j _
      fin_cases j
      all_goals
        dsimp [leafTerms]
        positivity) $ mem_univ i
  dsimp [inverseRadius, radius, EulerPacketParentTransverseCosts.inverseRadius, gramInverseEnvelope, coefficientRadius]
  grw [max_le_add_of_nonneg]
  simp_all [Fin.forall_fin_succ]
  assumption
  all_goals positivity

end EulerParentCoefficientPolynomial

namespace EulerParentInitializedRadius

open EulerPacketSourceRadius EulerPacketCorrectionPrimitive EulerParentCoefficientPolynomial EulerPacketParentPhysicalBudgets

def inputAt [Algebra ℝ A] (p : A → A) (x : A) :=
  let a := leafEnvelope x
  1+x+a+p a+3*a^3*x

def inputEnvelope : ℝ → ℝ := inputAt primitiveEnvelope

theorem inputEnvelope_bounds {K X} (hK : 1 ≤ K) (hKX : K ≤ X) :
    1 ≤ inputEnvelope X ∧ X ≤ inputEnvelope X ∧
    leafEnvelope K ≤ inputEnvelope X ∧ primitiveEnvelope (leafEnvelope X) ≤ inputEnvelope X ∧
    ∀ Cp, 0 ≤ Cp → Cp ≤ X → physicalCost K Cp ≤ inputEnvelope X := by
  rcases le_trans zero_le_one hK with hK0
  rcases le_trans zero_le_one (leaf_bounds X $ le_trans hK0 hKX).1 with hA
  rcases leafEnvelope_mono hK0 hKX with hl
  unfold inputEnvelope inputAt physicalCost
  and_intros
  rotate_right
  intros
  grw [le_trans (leaf_bounds K hK0).2.2.2.1 hl]
  all_goals nlinarith [pow_nonneg hA 3, primitive_components _ hA, frameAmplitude_nonneg K]

def sourceEnvelope X := sourceRadiusEnvelope $ inputEnvelope X

def sourcePolynomial := sourceRadiusEnvelope $ inputAt primitivePolynomial.comp X

open EulerPacketRadiusPolynomial in
theorem sourcePolynomial_eval X : sourcePolynomial.eval X=sourceEnvelope X := by
  unfold sourcePolynomial sourceEnvelope inputEnvelope inputAt sourceRadiusEnvelope primitiveLift weakEnvelope forwardEnvelope inverseBlockAt EulerPacketRadiusPolynomial.inverseEnvelope formEnvelope forcingEnvelope accelerationEnvelope operatorEnvelope projectedEnvelope endpointEnvelope coeffAt leafEnvelope leafTerms
  simp [sobolevInverseCost, eval_finsetSum, Fin.sum_univ_succ, primitivePolynomial_eval]

def parameterSize (K Ti TiTotal Cp B δ N : ℝ) := 1+K+Ti+TiTotal+Cp+B+δ⁻¹+N

end EulerParentInitializedRadius

end

-- Merged_PacketTailLinearBounds
-- Merged_PacketTailProductBounds

-- Merged_SmoothEulerEvolution
abbrev ContinuousL2Jets {K} [TopologicalSpace K]
    (A : K → SmoothL2Field Space) :=
  ∀ n, Continuous fun t ↦ (A t).jetLp n

namespace EulerOrdinarySobolev
open EulerSmoothSobolev Fin SmoothL2Field EulerMeanCutoffCurl EulerMeanVectorIdentities Laplacian Lp

section
variable (s) (A : SmoothL2Field V)

def wordEnergy :=
  ∑ n ∈ range $ s+1, ∑ w : Fin n → Fin 3, ‖toLp $ wordField A w‖^2

def WordBound M (A : SmoothL2Field V) :=
  ∀ n ≤ s, ∀ w : Fin n → Fin 3, ‖toLp $ wordField A w‖ ≤ M

theorem wordEnergy_nonneg : 0 ≤ wordEnergy s A := by
  unfold wordEnergy
  positivity

theorem wordBound_sqrt_energy :
    WordBound s √(wordEnergy s A) A :=
  fun _ hn w ↦ le_sqrt_of_sq_le $ by
  apply le_trans $ single_le_sum (fun _ _ ↦ sq_nonneg _) $ mem_univ w
  apply single_le_sum (fun _ _ ↦ by positivity) $ mem_range_succ_iff.2 hn

def integerEnergyProduction (A Q : SmoothL2Field Space) :=
  2*∑ n ∈ range $ s+1, ∑ w : Fin n → Fin 3,
    ⟪toLp $ wordField A w,toLp $ wordField Q w⟫

variable {s k r n} {M} {A : SmoothL2Field V}
theorem wordBound_wordField
    (h : WordBound (k+s) M A) (w : Fin k → Fin 3) : WordBound s M $ wordField A w := by
  induction w using snocInduction generalizing A
  simp_all
  rename_i j ih
  rw [wordField_snoc]
  exact ih fun n hn v ↦ by simpa [← wordField_snoc] using h (n+1) (by omega) $ snoc v j

section
variable (h : WordBound s M A)
include h
theorem wordBound_mono (hrs : r ≤ s) : WordBound r M A :=
  fun n hn ↦ h n $ le_trans hn hrs

theorem wordBound_jet_norm (hn : n ≤ s) : ‖jetLp A n‖ ≤ 3^n*M := by
  simpa using le_trans (jet_norm_le_word_sum A n) $ sum_le_sum fun w _ ↦ h n hn w

theorem wordBound_toLp : norm A.toLp ≤ M :=
  h 0 s.zero_le elim0

theorem wordBound_nonneg : 0 ≤ M :=
  le_trans (norm_nonneg _) $ wordBound_toLp h

end

open EulerSobolev in
theorem real_pointwise_H2 (A : SmoothL2Field Space) x :
    ‖A x‖ ≤ smoothEmbeddingConstant*∑ j ∈ range 3, ‖jetLp A j‖ := by
  have := smooth A
  simpa [tensorSobolevNorm, ← eLpNorm_norm, (complexify 3).norm_iteratedFDeriv_comp_left this.contDiffAt, norm_jetLp] using smooth_pointwise_le_H2 _ (by fun_prop)
    (fun j _ ↦ (integrable A j).of_le (((complexify 3).contDiff.comp this).continuous_iteratedFDeriv $ by simp).aestronglyMeasurable $ .of_forall fun x ↦ le_of_eq $ LinearIsometry.norm_iteratedFDeriv_comp_left _ this.contDiffAt $ by simp) x

theorem wordBound_pointwise {A : SmoothL2Field Space}
    (h : WordBound 2 M A) x : ‖A x‖ ≤ 13*smoothEmbeddingConstant*M := by
  grw [real_pointwise_H2 A x]
  simp [sum_range_succ]
  nlinarith [wordBound_jet_norm h zero_le_two, wordBound_jet_norm h one_le_two, wordBound_jet_norm h le_rfl, smoothEmbeddingConstant_nonneg]

theorem wordBound_coordinate {A}
    (h : WordBound s M A) (i : Fin 3) :
    WordBound s M $ mapField (proj i) A := fun n hn w ↦ by
  grw [wordField_map, ← norm_jetLp_zero, norm_jetLp_map_le, norm_jetLp_zero, h n hn w]
  exact mul_le_of_le_one_left (wordBound_nonneg h) $ EulerVectorCylinder.coordinate_norm_le 3 i
variable (A) (B : SmoothL2Field V)

section
variable {ι : Type*} (I : Finset ι) (A : ι → SmoothL2Field V)
@[simps] def sumField : SmoothL2Field V where
  field x := ∑ i ∈ I, A i x
  smooth := .sum fun i _ ↦ smooth $ A i
  integrable n := iteratedFDeriv_sum (fun i _ ↦ (A i).smooth.of_le natCastLeInftyPS) ▸ memLp_finsetSum' I fun i _ ↦ integrable (A i) n

theorem toLp_sumField :
    toLp (sumField I A) = ∑ i ∈ I, toLp (A i) :=
  ext $ (toLp_ae _).trans $ .symm $ by simpa [sumField, sum_fn] using
    (coeFn_finsetSum ..).trans $ eventuallyEq_sum fun i _ ↦ toLp_ae $ A i

end
theorem toLp_fieldNeg : toLp (fieldNeg A) = -toLp A := by aesop
theorem toLp_fieldSub : toLp (fieldSub A B) = toLp A-toLp B := by
  rw [fieldSub,toLp_addField,toLp_fieldNeg,sub_eq_add_neg]

variable (A : SmoothL2Field ℝ) (B : SmoothL2Field V) (M : ℝ)
def scalarProduct :=
  product (SmoothCoefficientPath.map (lsmul ℝ ℝ : CLM ℝ $ CLEnd V)
    $ coefficientPath (fun _ ↦ A) fun _ ↦ continuous_const) () B

@[simp] theorem scalarProduct_field x :
    scalarProduct A B x = A x • B x := by simp [scalarProduct, coefficientPath]

variable {A B M} in
theorem scalarProduct_norm_left (h : ∀ x, ‖A x‖ ≤ M) :
    ‖toLp $ scalarProduct A B‖ ≤ M*norm B.toLp :=
  norm_le_mul_norm_of_ae_le_mul $ by
    filter_upwards [toLp_ae $ scalarProduct A B, toLp_ae B] with x hp hb
    grw [hp, hb, scalarProduct_field, norm_smul, h]

variable {A B M} in
theorem scalarProduct_norm_right (h : ∀ x, ‖B x‖ ≤ M) :
    ‖toLp $ scalarProduct A B‖ ≤ M*norm A.toLp :=
  norm_le_mul_norm_of_ae_le_mul $ by
    filter_upwards [toLp_ae $ scalarProduct A B, toLp_ae A] with x hp ha
    grw [hp, ha, scalarProduct_field, norm_smul, mul_comm, h]

variable (i : Fin 3) (A : SmoothL2Field Space) (B : SmoothL2Field V)
attribute [local simp] coefficientPath in
@[simps! field]
def coordinateProduct :=
  scalarProduct (mapField (proj i) A) B

def advectionField :=
  sumField univ fun i ↦ coordinateProduct i A $ directionalField B $ axis i

@[simp] theorem advectionField_field x :
    advectionField A B x = fderiv ℝ B x (A x) := by
  rw [← (basisFun _ ℝ).sum_repr $ A x]
  simp [advectionField, axis]

end
section
variable {K} [TopologicalSpace K] [CompactSpace K] (U : K → SmoothL2Field Space)

theorem advection_jet_continuous (hU : ContinuousL2Jets U) n :
    Continuous fun t ↦ jetLp (advectionField (U t) (U t)) n :=
  (continuous_product_jet_aux n _ _ (coefficientPath _ $ continuous_jetLp_derivative U hU) U hU).congr fun t ↦
    jetLp_congr (funext fun _ ↦ by
      simp [coefficientPath]
      rfl) n

end

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (A B : SmoothL2Field V) (v)
theorem field_inner :
    ⟪toLp A,toLp B⟫=∫ x,⟪A x,B x⟫ :=
  integral_congr_ae $ A.toLp_ae.comp₂ (inner ℝ) B.toLp_ae

theorem field_directional_inner :
    ⟪toLp $ directionalField A v,toLp B⟫ =
      -⟪toLp A,toLp $ directionalField B v⟫ := by
  simp_rw [field_inner]
  have I (X Y : SmoothL2Field V) := memLp_one_iff_integrable.1 $ (innerSL ℝ).flip.memLp_of_bilin 1 X.memLp Y.memLp
  exact integral_bilinear_fderiv_right_eq_neg_left_of_integrable (I (directionalField B v) A) (I B $ directionalField A v) (I B A) (fun x _ ↦ B.smooth.differentiable nofun x) fun x _ ↦ A.smooth.differentiable nofun x

def wordMaximum n (A : SmoothL2Field Space) :=
  (univ : Finset $ Fin n → Fin 3).sup' univ_nonempty fun w ↦ ‖toLp $ wordField A w‖

variable (s) (A : SmoothL2Field Space)
theorem word_norm_le_maximum {n} (w : Fin n → Fin 3) :
    ‖toLp $ wordField A w‖ ≤ wordMaximum n A :=
  le_sup' (fun v ↦ ‖toLp $ wordField A v‖) $ mem_univ w

theorem wordMaximum_nonneg n : 0 ≤ wordMaximum n A :=
  le_trans (norm_nonneg _) $ word_norm_le_maximum A 0

theorem wordMaximum_logconvex n :
    wordMaximum (n+1) A^2 ≤ wordMaximum n A*wordMaximum (n+2) A := by
  rcases exists_mem_eq_sup' univ_nonempty (‖toLp $ wordField A ·‖) with ⟨w,-,hw⟩
  erw [wordMaximum, hw, ← real_inner_self_eq_norm_sq, field_directional_inner]
  grw [neg_le_abs, abs_real_inner_le_norm]
  gcongr
  apply wordMaximum_nonneg
  apply word_norm_le_maximum
  exact word_norm_le_maximum A $ cons _ w

def tensorNorm  := ∑ n ∈ range $ s+1, ‖jetLp A n‖

theorem tensorNorm_eq :
    tensorNorm s A=realTensorSobolevNorm 3 s A := by
  simp [tensorNorm,realTensorSobolevNorm,norm_jetLp]

theorem tensorNorm_nonneg : 0 ≤ tensorNorm s A := by
  unfold tensorNorm
  positivity

theorem wordBound_tensorNorm : WordBound s (tensorNorm s A) A :=
  fun _ hn w ↦ le_trans (wordField_toLp_norm_le A w) $ single_le_sum (fun _ _ ↦ norm_nonneg _) $ mem_range_succ_iff.2 hn
-- Merged_OrdinaryH3Energy
open Function PiLp EulerVectorCalculus EulerMeanPressure EulerMeanClassical EulerSmoothFieldSobolevTime EulerTransportDerivatives

def h3ProductConstant :=
  1+13*smoothEmbeddingConstant+4*(1+3*sobolevConstant)^2

theorem h3ProductConstant_nonneg : 0 ≤ h3ProductConstant := by
  unfold h3ProductConstant
  positivity [smoothEmbeddingConstant_nonneg]

section
theorem solenoidal_orbit :
    SmoothOrbit $ solenoidalProjection A.toLp := by
  simpa [SmoothOrbit, solenoidalProjection_translation, comp_def] using solenoidalProjection.contDiff.comp A.translation_contDiff

variable (p : Space → ℝ)
variable {A p} in
theorem gradient_mem (hp : ContDiff ℝ ∞ p) (hgrad : ∀ x, A x=gradient p x) :
    toLp A ∈ EulerMeanSolenoidal.gradientSpace := by
  let B := smoothL2Field _ $ solenoidal_orbit A
  rcases smoothL2Field_toLp _ $ solenoidal_orbit A with hB
  rcases B.smooth with hs
  rcases gradientSpace_radial_potential
    (toLp_fieldSub A B ▸ hB ▸ sub_solenoidalProjection_mem_gradient _)
    (toLp_ae _) (smooth _) with ⟨hq,-,hgradR⟩
  have hc : vectorCurl B = 0 := by
    ext x i
    simp [-fieldSub_fields, show B.field = gradient (p - _) from funext fun x ↦ by
      rw [gradient, fderiv_sub (hp.differentiable nofun x) $ hq.differentiable nofun x, map_sub, ← gradient, ← gradient, ← hgrad, hgradR, fieldSub_field, sub_sub_cancel], vectorCurl, EulerMeanHarmonic.gradient_coordinate]
    exact sub_eq_zero_of_eq $ partialDerivative_comm _ (contDiff_infty.1 (hp.sub hq) 2) ..
  have hD x : Δ B.field x = 0 := by simpa [↓hc, funext $ solenoidal_representative_divergence (solenoidalProjection_mem _) hs $ hB ▸ toLp_ae B, vectorCurl, curl, partialDerivative, gradient, ← Pi.zero_def] using congrFun (vectorCurl_vectorCurl _ hs) x
  have h : ∑ i, ‖toLp $ directionalField B $ axis i‖^2 = 0 := by
    simp_rw [← real_inner_self_eq_norm_sq, field_directional_inner, sum_neg_distrib, ← inner_sum, ← toLp_sumField, field_inner]
    convert neg_zero
    convert integral_zero Space ℝ
    rw [← inner_zero_right $ B _, ← hD, vector_laplacian_eq_sum _ hs]
    rfl
  simp [sum_eq_zero_iff_of_nonneg] at h
  have hc := is_const_of_fderiv_eq_zero (hs.differentiable nofun) fun x ↦ coe_injective $ (basisFun 2 ℝ _).ext fun i ↦ by

    simpa [axis] using congrFun (Measure.eq_of_ae_eq ((toLp_ae _).symm.trans $ eq_zero_iff_ae_eq_zero.1 $ h i) (smooth _).continuous continuous_const) x
  exact solenoidalProjection_eq_zero_iff.1 $ hB ▸ eq_zero_iff_ae_eq_zero.2 (B.toLp_ae.trans $ .of_forall fun x ↦ by simpa [hc x 0, memLp_const_iff] using (funext (hc · 0) ▸ memLp B :))

theorem advection_inner_zero (B : SmoothL2Field Space)
    (hdiv : ∀ x, divergence A x=0) :
    ⟪toLp $ advectionField A B,toLp B⟫=0 := by
  -- Pair the gradient of the kinetic energy with the divergence-free field A.
  let Y := product (SmoothCoefficientPath.map realAdjoint $
    coefficientPath (fun _ ↦ derivative B) fun _ ↦ continuous_const) () B
  have hY x : Y x = adjoint (fderiv ℝ B x) (B x) := by
    simp [Y, coefficientPath]
    rfl
  simpa [field_inner, hY, adjoint_inner_right, real_inner_comm] using pressure_pairing_zero
    (gradient_mem (A := Y) (contDiff_const.mul $ B.smooth.norm_sq ℝ) fun x ↦ ext_inner_right ℝ fun v ↦ by
      rw [hY, adjoint_inner_left, inner_gradient_left,
        ((B.smooth.differentiable nofun x).hasFDerivAt.norm_sq.const_mul 2⁻¹).fderiv]
      simp)
    $ show toLp A ∈ _ from smooth_mem_solenoidal A.smooth A.memLp hdiv

variable {A p} in
theorem potential_smooth (hp : Differentiable ℝ p) (hgrad : ∀ x, A x=gradient p x) :
    ContDiff ℝ ∞ p :=
  contDiff_infty_iff_fderiv.2 ⟨hp, by
    convert (toDual ℝ Space).contDiff.comp A.smooth
    funext
    simp_all [← toDual_gradient]⟩
variable (hA : toLp A ∈ solenoidalSpace) {n} (w : Fin n → Fin 3)
theorem projection_word :
    solenoidalProjection (wordField A w).toLp = wordDerivative axis
      (translation · (solenoidalProjection A.toLp)) w 0 := by
  simp_rw [word_toLp_eq_orbit,← wordDerivative_comp_clm solenoidalProjection A.translation_contDiff, solenoidalProjection_translation]
  rfl

include hA in
theorem word_solenoidal : toLp (wordField A w) ∈ solenoidalSpace := by
  apply solenoidalSpace.starProjection_eq_self_iff.mp
  erw [projection_word, solenoidalSpace.starProjection_eq_self_iff.mpr hA, word_toLp_eq_orbit]

def ordinaryWordOperator :=
  (EulerCylinderSpatialMean.mean).comp
    $ wordOperator ⟨⟨n, lt_add_one n⟩,fun i ↦ (w i).succ⟩
theorem ordinaryWordOperator_apply :
    ordinaryWordOperator w (ordinarySobolev n A.toLp A.translation_contDiff)=
      toLp (wordField A w) := by
  change mean ((ordinarySobolev ..).val _) = _
  erw [ordinarySobolev_coordinate, mean_embedding]
  unfold coordinateTuple
  simp [word_toLp_eq_orbit, wordDerivative, axis]
theorem wordField_neg :
    wordField (fieldNeg A) w=fieldNeg (wordField A w) := wordField_map ..








end
section

variable {K} [TopologicalSpace K]
section
variable (A : K → SmoothL2Field Space) (hA : ContinuousL2Jets A)

variable {n} (w : Fin n → Fin 3)
def ordinaryWordPath  :=
  (ordinaryWordOperator w).compLeftContinuous ℝ K $ sobolevPath A hA n

@[simp] theorem ordinaryWordPath_apply t :
    ordinaryWordPath A hA w t=toLp (wordField (A t) w) :=
  ordinaryWordOperator_apply ..






end
variable {T} (hT : 0 ≤ T)
  {A B : EvolutionInterval T → SmoothL2Field Space}
  (hA : ContinuousL2Jets A)
  (hB : ContinuousL2Jets B)
  (hd : ∀ t (ht : t ∈ Ioo 0 T) x,
    HasDerivAt (fun r ↦ A (projIcc 0 T hT r) x)
      (B ⟨t, Ioo_subset_Icc_self ht⟩ x) t)
include hA hB hd
theorem ordinaryWord_hasDerivWithinAt {n} (w : Fin n → Fin 3) t :
    HasDerivWithinAt (fun r ↦ toLp $ wordField (A $ projIcc 0 T hT r) w)
      (wordField (B t) w).toLp (EvolutionInterval T) t := by
  simpa [comp_def, extendPath, sobolevPath, restrict_sobolev, ordinaryWordOperator_apply] using ((ordinaryWordOperator w).comp $ restrictOperator le_self_add).hasFDerivAt.comp_hasDerivWithinAt _ $ EulerSeparatingTimeDerivative.hasDerivWithinAt T hT (sobolevPath A hA _) (sobolevPath B hB _) (observation _ le_add_self) (fun u v h ↦ value_injective $ ext $ by exact (EulerSobolevPointEvaluation.representative_ae _).trans $ .trans h.eventuallyEq (EulerSobolevPointEvaluation.representative_ae _).symm) (fun _ r hr ↦ by simpa [extendPath, sobolevPath, observation_apply] using hd r hr _) t

theorem wordEnergy_hasDerivWithinAt s t :
    HasDerivWithinAt (wordEnergy s $ A $ projIcc 0 T hT ·)
      (2*∑ n ∈ range $ s+1, ∑ w : Fin n → Fin 3,
        ⟪toLp $ wordField (A t) w,toLp $ wordField (B t) w⟫) (EvolutionInterval T) t := by
  simp [mul_sum]
  exact .fun_sum fun n _ ↦ .fun_sum fun w _ ↦ by simpa using (ordinaryWord_hasDerivWithinAt hT hA hB hd w t).norm_sq
end

variable (B : SmoothL2Field Space)
def LeafBound k0 s C :=
  ∀ k l (w : Fin k → Fin 3) (v : Fin l → Fin 3) i, k0 ≤ k → 0 < l → k+l ≤ s → ‖toLp $ coordinateProduct i (wordField A w) $ wordField B v‖ ≤ C

def transportCommutator {n} (w : Fin n → Fin 3) :=
  fieldSub (wordField (advectionField A B) w) $ advectionField A $ wordField B w

variable {A B}
open ENNReal in
theorem coordinateProduct_mixed {M N s t k l} (hA : WordBound s M A) (hB : WordBound t N B) (w : Fin k → Fin 3) (v : Fin l → Fin 3) i : k+l+2 ≤ s+t ∧ k ≤ s ∧ l ≤ t →
    ‖toLp $ coordinateProduct i (wordField A w) $ wordField B v‖ ≤ h3ProductConstant*M*N := by
  rintro ⟨h, hk, hl⟩
  rcases wordBound_nonneg hA with hM
  rcases wordBound_nonneg hB with hN
  have := smoothEmbeddingConstant_nonneg
  unfold h3ProductConstant
  by_cases h1 : k+2 ≤ s
  apply le_trans $ scalarProduct_norm_left (le_trans (norm_apply_le _ i) $ wordBound_pointwise (wordBound_wordField (wordBound_mono hA h1) w) ·)
  gcongr
  nlinarith
  apply hB _ hl
  by_cases h2 : l+2 ≤ t
  apply le_trans $ scalarProduct_norm_right $ wordBound_pointwise $ wordBound_wordField (wordBound_mono hB h2) v
  rw [mul_right_comm]
  gcongr
  nlinarith
  simpa [wordField_map] using wordBound_coordinate hA i k hk w
  have four_bound {M} {A : SmoothL2Field Space} : WordBound 1 M A →
      MemLp A 4 ∧ lpNorm A 4 volume ≤ M+sobolevConstant*(3*M) := by
    intro h
    cases memLp A
    rename_i hm hfin
    rcases And.intro (eLpNorm_norm_rpow (μ := volume) (p := 2) A three_pos) $ eLpNorm_norm_rpow (μ := volume) (p := 1) A four_pos with h3
    norm_num at h3
    rcases (ENNReal.pow_le_pow_left_iff four_ne_zero).1 $ le_trans (by simpa [Pi.mul_def, ← pow_succ, h3] using eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hm.norm $ hm.norm.fun_pow 3) $ le_of_le_of_eq (mul_le_mul' (ENNReal.pow_le_pow_left $ le_trans (le_of_le_of_eq (le_trans (eLpNorm_lim_le_liminf_eLpNorm (cutoffField_smooth _ A.smooth · |>.continuous.aestronglyMeasurable) _ $ .of_forall $ cutoffField_tendsto _) $ liminf_le_liminf $ .of_forall fun n ↦ by
        simp [cutoffDerivativeLp, compactDerivative]
        exact eLpNorm_le_eLpNorm_fderiv_of_eq_inner volume (contDiff_infty.1 (cutoffField_smooth _ A.smooth n) 1) (cutoffField_compact _ n) one_le_two Module.finrank_pos $ by norm_num) (Tendsto.const_mul (cutoffDerivativeLp_tendsto _ A.smooth A.memLp A.derivative.memLp).enorm $ by simp).liminf_eq) le_add_self) le_self_add) (pow_succ ..).symm with h4'
    use ⟨hm, lt_of_le_of_lt h4' $ by finiteness⟩
    grw [← toReal_eLpNorm hm, h4', toReal_add_le]
    simp
    gcongr
    exact field_norm A ▸ wordBound_toLp h
    rfl
    change norm A.derivative.toLp ≤ _
    simpa [← norm_jetLp_zero, norm_derivative_jetLp] using wordBound_jet_norm h le_rfl
    finiteness
  cases four_bound $ wordBound_wordField (wordBound_mono hA $ by omega) w
  cases four_bound $ wordBound_wordField (wordBound_mono hB $ by omega) v
  rename_i hX hX' hY hY'
  let : ENNReal.HolderTriple 4 4 2 := .of_toReal $ by
    constructor
    all_goals norm_num
  grw [field_norm, toReal_eLpNorm (memLp _).1, lpNorm_mono_real (hY.norm.mul' hX.norm) fun x ↦ by grw [coordinateProduct_field, norm_smul, norm_apply_le], lpNorm_norm_mul_le hX hY, hX', hY']
  nlinarith [mul_nonneg hM hN]
  exact lpNorm_nonneg
theorem advection_directional v :
    directionalField (advectionField A B) v =
      addField (advectionField A $ directionalField B v)
        (advectionField (directionalField A v) B) := by
  apply field_ext
  funext
  simp [funext $ advectionField_field A B]
  apply directional_transport_commutator v _ _ A.smooth B.smooth

theorem advection_gen {k0 s C} (h : LeafBound A B k0 s C) {n k l} (hk : k0 ≤ k) (horder : n+k+l < s) (a : Fin n → Fin 3) (w : Fin k → Fin 3) (v : Fin l → Fin 3) :
    ‖toLp $ wordField (advectionField (wordField A w) $ wordField B v) a‖ ≤ 3*2^n*C := by
  induction a using snocInduction generalizing k l
  simpa [advectionField, toLp_sumField, wordField] using norm_sum_le_of_le univ fun i _ ↦ h _ _ w (cons i v) i hk l.succ_pos $ by omega
  rename_i j ih
  rw [wordField_snoc,advection_directional,wordField_add]
  apply le_of_le_of_eq $ norm_add_le_of_le (ih hk ?_ w $ cons j v) $ ih ?_ ?_ (cons j w) v
  ring
  all_goals omega

theorem commutator_gen {s C} (h : LeafBound A B 1 s C) (hC : 0 ≤ C) {n l} (horder : n+l < s) (a : Fin n → Fin 3) (v : Fin l → Fin 3) :
    ‖toLp $ transportCommutator A (wordField B v) a‖ ≤ 3*2^n*C := by
  simp_rw [transportCommutator, toLp_fieldSub]
  induction a using snocInduction generalizing l
  simpa
  rename_i j ih
  simp_rw [wordField_snoc, advection_directional, wordField_add, toLp_addField, add_sub_right_comm]
  apply le_of_le_of_eq $ norm_add_le_of_le (ih ?_ $ cons j v) $ advection_gen h le_rfl horder _ ![j] v
  ring
  omega

variable (A)

variable (P)



def eulerRhs :=
  fieldNeg $ addField (advectionField A A) P

variable (m)

def tameEnergyConstant  :=
  6*h3ProductConstant*∑ n ∈ range $ m+1, 6^n

theorem tameEnergyConstant_nonneg : 0 ≤ tameEnergyConstant m := by
  unfold tameEnergyConstant
  positivity [h3ProductConstant_nonneg]

def gradientEnergyConstant  := 54*∑ n ∈ range 4, (6 : ℝ)^n

structure Evolution (T : ℝ) (hT : 0 ≤ T) where
  velocity : EvolutionInterval T → SmoothL2Field Space
  pressureForce : EvolutionInterval T → SmoothL2Field Space
  velocity_continuous : ContinuousL2Jets velocity
  pressure_continuous : ContinuousL2Jets pressureForce
  solenoidal : ∀ t, toLp (velocity t) ∈ solenoidalSpace
  gradient : ∀ t, toLp (pressureForce t) ∈ EulerMeanSolenoidal.gradientSpace
  time_law : ∀ t (ht : t ∈ Ioo 0 T) x,
    HasDerivAt (fun r ↦ velocity (projIcc 0 T hT r) x)
      (-fderiv ℝ (velocity ⟨t, Ioo_subset_Icc_self ht⟩) x
        (velocity ⟨t, Ioo_subset_Icc_self ht⟩ x)-
          pressureForce ⟨t, Ioo_subset_Icc_self ht⟩ x) t

namespace Evolution

variable {T hT} (U V : Evolution T hT) (t) (n)

def derivative :=
  fun t ↦ eulerRhs (velocity U t) $ pressureForce U t

theorem derivative_field x :
    derivative U t x = -fderiv ℝ (velocity U t) x (velocity U t x)-
      pressureForce U t x := by
  simp [derivative, eulerRhs]
  abel

theorem derivative_continuous :
    Continuous fun t ↦ jetLp (derivative U t) n :=
  continuous_jetLp_mapField _ _ (continuous_jetLp_addField (advection_jet_continuous _ U.velocity_continuous) U.pressure_continuous) n

def difference :=
  fieldSub (velocity V t) $ velocity U t

end Evolution

end EulerOrdinarySobolev

end
open EulerPacketCorrectionConstants EulerPacketCorrectionScalar EulerPacketRadiusPolynomial EulerPacketTerminalDatum Real

noncomputable section

section

namespace EulerAllOrderDriftCorrection
open EulerCorrectionOperators EulerSobolevTransport
variable {T} (A : Data T) (Z : FieldTower T)
def pointNonlinearity (t : EvolutionInterval T) x :=
  A.linear t x (Z.pointField t x) +
    fieldFDeriv (Z.pointField t) x (transportDirection A.κ A.direction $ Z.pointField t x) +
    ∑ i : Fin 3, (Z.pointField t x) i •
      (A.quadratic i t) x (Z.pointField t x)

variable (q) (hq : 6 ≤ q) (t)
open Lp in
theorem nonlinearity_value_ae :
    (value $ nonlinearity A hq t $ Z.realization (q+1) t) =ᵐ[liftMeasure] pointNonlinearity A Z t :=
  have hu := Z.value_eq (q+1) t ▸ Z.pointField_ae t
  ((coeFn_add _ _).trans $ (coefficientSobolevOperator_value _ _ ▸ ((A.linear t).operator_ae $ value $ truncateOperator q $ Z.realization (q+1) t).trans $ hu.mono fun _ ↦ congrArg _).add $ (coeFn_add _ _).trans $ (transportBilinear_ae hq _ _ _ _ _ _ hu hu $ Z.pointField_smooth t).add (by
    erw [algebraicBilinear_apply]
    change ⇑(valueOperator q (∑ i : Fin 3, _)) =ᵐ[_] _
    rw [map_sum]
    filter_upwards [coeFn_fun_finsetSum _ fun i ↦ value $ coefficientSobolevOperator _ _, ae_all_iff.mpr fun i ↦ (A.quadratic i t).operator_ae _, ae_all_iff.mpr fun i ↦ EulerSobolevL2Product.productHq_ae hq _ (EulerVectorCylinder.coordinate_norm_le 3 i) .., hu] with x hx h1 h2 h3
    erw [hx]
    congr 1
    funext i
    erw [coefficientSobolevOperator_value, h1, h2, h3, map_smul]
    rfl)).trans (.of_forall fun x ↦ by
    simp [pointNonlinearity, ← velocityComponents_direction, add_assoc]
    rfl)

end EulerAllOrderDriftCorrection

-- Merged_PacketCoordinateSobolev
namespace EulerPacketCoordinates

/-! The actual coordinate residual identity in every finite Sobolev space.
This discharges the approximation equation, using the source coefficients
and the genuine packet Fields rather than an assumed residual equation. -/

open EulerCylinderSmoothOrbit


variable (D : Data U)

def normalizedResidual (k : ℝ) (W : VectorField) (p : ScalarField) (z : Domain) :=
  k • rawInverse D z (slicedMomentumResidual (EvolutionInterval D.T) k⁻¹
    (rawInverse D z) (D.strain z) (D.normalField z) W p z)

variable (k) (hk : k ≠ 0) (hk' : |k⁻¹| ≤ 1)
  {W Wt} (G : Field D.T W) (Gt : Field D.T Wt)
  (hW : TimeDerivative D.T_nn G Gt) (p)
  (R : Field D.T $ normalizedResidual D k W p)
  (Pa : Field D.T $ coordinatePressure D k p)

/-- The data used for cancellation has the literal normalized packet field
and residual. Its coefficients are the original deformation coefficients. -/
def coordinateData :=
  correctionDataOfFields D k⁻¹ hk' (coordinateField D G k) R
variable {D hk' G Gt p R Pa} in
include hk hW in
open EulerAllOrderDriftCorrection EulerSpatialSobolevInverse Lp QuotientAddGroup Data SmoothCoefficient SpatialCoefficient FieldTower in
theorem approximation_hasDerivAt  q hq  t (ht : t ∈ Ioo 0 D.T) :
    let A := coordinateData D k hk' G p R
    let s : EvolutionInterval D.T := ⟨t, Ioo_subset_Icc_self ht⟩
    HasDerivAt (extendPath D.T_nn $ A.approximation.realization q)
      (A.residual.realization q s - nonlinearity A hq s
        (A.approximation.realization (q+1) s) -
          coefficientSobolevOperator (A.metric.jet q s) (Pa.toFieldTower.realization q s)) t := by
  intro A s
  have hv {X : FieldTower _} := value_eq X q s ▸ pointField_ae X s
  refine ((Field.toFieldTower_hasDerivWithinAt _ _ _ (coordinateField_time D G Gt k hW) q s).congr_deriv $ value_injective $ ext $ hv.trans $ .trans ?_
    ((coeFn_sub _ _).trans $ ((coeFn_sub _ _).trans $ hv.sub $
      nonlinearity_value_ae ..).sub $ coefficientSobolevOperator_value .. ▸ (operator_ae ..).trans $ hv.mono fun x ↦ congrArg _).symm).hasDerivAt $ Icc_mem_nhds_iff.2 ht
  filter_upwards with ⟨x, θ⟩
  induction θ using induction_on
  rename_i θ
  let z : Domain := (s,x,θ)
  rcases congrArg (k • rawInverse D z ·) $ DFunLike.congr_fun (((((D.F.smooth s).differentiable nofun x).hasFDerivAt.comp _ hasFDerivAt_fst).clm_apply
      (((coordinateField D G k).raw_smooth s).differentiable nofun z.2).hasFDerivAt).fun_const_smul k⁻¹).fderiv $ (rawInverse D z $ W z,0) + ⟪m₀ D, coordinate D k W z⟫ • (0,1) with h
  rw [map_add, map_smul] at h
  simp [pointNonlinearity, A,
    coordinateData, correctionDataOfFields, correctionData, linearTower, quadraticTower, metricTower,
    ← (raw_eq · s x θ),
    Field.toFieldTower_pointField_raw,
    normalizedResidual, slicedMomentumResidual, linearPart, slowPressure, fastPressure,
    slowAdvection, fastAdvection, G.slicedJet_temporal D.T_pos Gt hW, slicedJet_space, slicedJet_angle]
  erw [← Field.raw_fderiv, ← algebraic]
  simp [slicedJet, coordinate, transportDirection, algebraic_formula, inner_smul_right,
    adjoint_inner_left, coordinatePressure, pressureGradient, rawFrame, rawInverse,
    strain, strain_equation D, inverse_right D, hk, normalField, inverseDerivative, pathCompositionMap, compositionMap, bilinearMap, bilinearLinear, bilinearValue, AddMonoidHom.compLeftContinuous, z, inverse_left D] at h ⊢
  linear_combination (norm := module) -h

end EulerPacketCoordinates

open EulerMeanPacketProvider EulerTransversePacketForward EulerCylinderSmoothOrbit Prod ProfileRegularity ProfileBudget EulerPacketCylinderField.Field Finset
-- Merged_PacketFieldParityAlgebra
namespace EulerPacketCylinderField.Field

open JointOdd ContinuousMap

variable {T} {raw} (G : Field T raw)
abbrev ReflectionOdd  :=
  ∀ t, reflection (G t) = -G t

variable {G} in
theorem reflectionOdd_of_raw (h : JointOdd T raw) : ReflectionOdd G :=
  (reflection_neg_of_raw_odd G · $ h _)

variable {G} {q d R}
def freeze (G : Field T raw) (t : EvolutionInterval T) :
    Field T fun z ↦ raw (t,z.2) :=
  let L := (const ℝ $ EvolutionInterval T).comp $ evalCLM ℝ t
  ofLifted (L G.path) (L.contDiff.comp G.orbit)
    (fun _ ↦ pointField G.orbit t)
    (fun _ ↦ pfCont t)
    (fun _ ↦ pointField_ae _ t)
    fun _ ↦ raw_eq _ t

theorem WordBound.freeze_normalized {hT g hg}
    (hG : WordBound (normalized G hT g hg) q R 1 d) t :
    WordBound (freeze G t) q R (g t) d := by
  let F := normalized G hT g hg
  simpa [abs_of_pos, hg] using (WordBound.smul (G := freeze F t) (fun n ↦ le_trans (constantPath_block_le q (path_evaluation_smooth F.orbit t) ..) $ le_trans (trace_block_le q F.orbit t ..) $ hG n) $ g t).of_path_eq $ ext fun _ ↦ symm $ smul_inv_smul₀ (hg t).ne' _

variable (h : ReflectionOdd G)
include h

theorem ReflectionOdd.smul  c :
    ReflectionOdd $ smul G c :=
  reflectionOdd_of_raw $ .smul (raw_odd_of_reflection_neg G · $ h _) c

theorem ReflectionOdd.multiply
    {a} (A : MatrixCoefficient T a)
    (ha : JointEven T a) :
    ReflectionOdd $ A.multiply G :=
  reflectionOdd_of_raw $ matrix_apply (raw_odd_of_reflection_neg G · $ h _) a ha

end EulerPacketCylinderField.Field

-- Merged_PacketForwardForcedBounds
section
variable {T : ℝ} (M : Data) [CompleteSpace U] {D : Data U}
namespace EulerTransversePacketForward.Budget
open HistoryData
def pressureAmplitude {q} (L : Budget D LiftAxis q) (N : NormalBudget D q L.R)  :=
  wavePressure N 1 L.commonCost

variable (L : Budget D LiftAxis 6) (N : NormalBudget D 6 L.R)
def gradeRadius C :=
  scaledWaveRadius C L.R L.commonCost N.blockAmplitude $ pressureAmplitude L N

abbrev GradeGuards C :=
  WaveGuards C L.R L.commonCost N.blockAmplitude $ pressureAmplitude L N

open Forcing in
variable {N} in
theorem grade_fields {C} (W : GradeGuards L N C) {raw} {G : Forcing D raw} {I : InitialData D} {c} (hc : 0 < c) d e (hroom : d+3 ≤ e)
  (hforce : NormalizedBound 6 L.positive (forcingPath G) L.R (c*C) d)
  (hinitial : OrbitBound 6 (translate · (I.value : CylinderL2 U)) L.R (c*C) d) :
    WaveGrades (vectorField G I) (vectorDerivativeField G I) (vector_mean_zero G I)
      (pressurePath_orbit G I) (scalar_eq_pointField G I) (smul_profile_pos L.positive hc) L.R e := by
  refine (pair_amplitude_bounds (fun _ _ ↦ (_, _))
      (fun H J ↦ ⟨velocityPath_orbit H J, derivativePath_orbit H J⟩)
      (fun H J Y Z a he hi ↦ velocityPath_eq_smul _ _ he hi ▸ derivativePath_eq_smul _ _ he hi ▸ rfl)
      (fun _ _ _ _ ↦ ?_) G I (mul_nonneg hc.le W.data_nonneg) hforce hinitial).elim
    (waveGradeBounds _ _ _ _ N hc L.radius_one zero_le_one L.commonCost_nonneg W le_self_add hroom G.path_orbit (by simpa using hforce) · · rfl)
  constructor
  all_goals
    intro
    cases L
    unfold commonCost
  on_goal 2 =>
    grw [← le_add_of_nonneg_left (cost_nonneg _).1]
    apply source_derivative_normalized_bound (hRi := by assumption) (hR := by assumption)
  grw [← le_add_of_nonneg_right (cost_nonneg _).2]
  apply source_velocity_normalized_bound (hR := by assumption)
  all_goals first | assumption | positivity | apply majorant_nonneg; linarith | exact standard_norm_TransversePacketJoinedBounds

end EulerTransversePacketForward.Budget
namespace EulerPacketCylinderField.ProfileRegularity

/-! Assemble the finite velocity, its time derivative, and its remainder from the same profiles. -/

variable {N} {a : ℕ → Profile} {support}
  (hT : 0 < T) (G : ∀ i ≤ N, ProfileRegularity T hT.le support $ a i)

def velocityGradeField i : Field T $ assembledVelocity N a i :=
  assembleFamily N _ _
    (fun j hj ↦ (G j hj).high.add (G j hj).mean) (fun j hj ↦ (G j hj).corrector) i

def velocityGradeDerivativeField i :=
  assembleFamily N _ _
    (fun j hj ↦ actualTimeDerivative
      hT $ (G j hj).high_time.add (G j hj).mean_time)
    (fun j hj ↦ (G j hj).correctorDerivative) i

def velocityField κ :=
  evaluateFamily (N+1) κ _ $ velocityGradeField hT G

def velocityDerivativeField κ :=
  evaluateFamily (N+1) κ _ $ velocityGradeDerivativeField hT G

variable {hT G} in
theorem velocityField_time {κ} :
    TimeDerivative hT.le (velocityField hT G κ) $ velocityDerivativeField hT G κ := by
  intro t
  delta extendPath
  simp [velocityField, velocityDerivativeField, evaluateFamily, Field.congr, finsetSum, ofLifted]
  refine .fun_sum fun i _ ↦ TimeDerivative.smul ?_ _ t
  unfold velocityGradeField velocityGradeDerivativeField assembleFamily truncateFamily
  repeat' split
  all_goals first | omega | solve_by_elim [hasDerivWithinAt_const, corrector_time, TimeDerivative.add, high_time, mean_time]

open CoefficientBudget

def primaryRemainderField (hN : 1 ≤ N) (ha : a 0=0) (hb : (a 1).mean=0) κ :
    Field T $ fieldSum (N+1) κ (assembledVelocity N a)-κ • (a 1).high :=
  (evaluateRemainder (N+1) le_add_self κ (assembledVelocity N a) $ velocityGradeField hT G).congr
    $ by simp_all [assembledVelocity, assemble_interior]

variable {S R} (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i) (hR : 1 ≤ R) (ha : a 0=0) (hb : (a 1).mean=0) (hN : 1 ≤ N)
include hG hR ha in
theorem velocityGradeBounds n :
    WordBound (velocityGradeField hT G n) 6 R (3*S.H0^(2*n)) (highShift n) ∧
    WordBound (velocityGradeDerivativeField hT G n) 6 R (3*S.H0^(2*n)) (highShift n) := by
  constructor
  all_goals apply wordBound_assembleFamily _ _ hR S.H0_one_le
  all_goals
    rintro (_ | i) hi
    apply (wordBound_of_zero _ _ _ _).mono_amplitude (by linarith) <;> simp_all [rawTimeDerivative]
    cases hG _ hi i.succ_pos
    rename_i hh hhd hm hmd hco hcd _
    rcases S.high_le_coarse _ i.succ_pos with hc
    try
      rw [two_mul $ _^_]
      refine .add ?_ $ .mono_shift ?_ hR
        (pow_nonneg S.H0_pos.le _) $ Nat.sub_le_sub_left (show 80 ≤ 140 by decide) _
  exact unnorm hh hc
  exact unnorm hm $ S.mean_le_coarse _
  exact unnorm hco hc
  exact unnorm hhd hc
  exact unnorm hmd $ S.mean_le_coarse _
  exact unnorm hcd hc

variable {O} {C : CoefficientData period T O} (BC : CoefficientBudget C) (hRc : sobolevCoefficientRadius LiftAxis BC.Rc ≤ R) (k) (hk : 4 ≤ k) (hbase : tailBase R S.H0 BC.termCost N ≤ k^(1/100 : ℝ))
include hG hR hk hbase
include ha hN hRc in
theorem normalized_tail_bound X
    (hcoef : multiplierCost BC ≤ k^(1/100 : ℝ))
    (hX : 6 ≤ X) (hNX : X-1 ≤ (N : ℝ)) :
    WordBound ((C.inverse.multiply $ tailSumField hT G C ha k⁻¹).smul k) 6 (4*R)
      (exp $ -(7/10)*X*log k) 0 := by
  let H0 := S.H0

  have := S.H0_one_le
  have := multiplierCost_nonneg BC
  have := termCost_nonneg BC
  rcases le_trans zero_le_one hR with h0
  rcases mul_nonneg zero_le_four h0 with h4
  rcases lt_of_lt_of_le zero_lt_four hk with hk0
  rcases tailBase_nonneg R H0 _ this N with hB
  set B := tailBase R H0 BC.termCost N
  refine (normalized_inverse_bound BC (wordBound_finsetSum (s := (tailGrades N).attach) (B*(B/k)^·.1) fun ⟨n, hn⟩ _ ↦ ?_) (by positivity) (by linarith) k hk0.le).mono_amplitude h4 ?_
  have hJ {i} {F : SpatialJetField T (knownJets O (N+1) a · i)} := (velocityGradeBounds hT G hG hR ha i).1.of_raw_eq (H := F.field) $ by
      intros
      cases i
      all_goals simp [assembledJets_eq_velocityJet, ha, assembledJets, assembledVelocity, assemble, truncate, shiftUp, slicedJet]
      split_ifs
      all_goals rfl
  have WC {f M c d m} {Y : ∀ i j, Field T $ f i j} (hc : c*d ≤ slowCost BC) (hm : m ≤ n+1) (hY : ∀ {i j}, WordBound (Y i j) 6 R (c*(d*(3*H0^(2*i)))*(3*H0^(2*j))) $ highShift i+highShift j+1) : WordBound (convolution M m f Y) 6 R _ (110*(n+1)) :=
    wordBound_finsetSum _ fun i _ ↦ wordBound_finsetSum _ fun j _ ↦ by
      split
      exact hY.mono_amplitude (B := 9*termCost BC*H0^(2*n+2)) h0 (le_of_eq_of_le (by ring : _ = 9*(c*d)*H0^(2*(i+j))) $ by
        gcongr
        linarith [slowCost_le BC]
        omega) |>.mono_shift hR (by positivity) $ by
        unfold highShift
        omega
      exact (wordBound_zero _ _ _).mono_amplitude h0 $ by positivity
  refine ((((WordBound.add (A := H0^(2*n+2)*termCost BC) ?_
    $ (WC le_rfl le_self_add $ by exact (hJ.multiply _ _ _ BC.Rc_nonneg BC.amplitude_nonneg (by positivity) hRc BC.inverse_bound).spatialTransport hJ h0 (by positivity) $ by positivity).add
    $ WC BC.fastCost_le_slowCost le_rfl $ by exact (hJ.multiply C.normal.normalMatrix _ _ BC.Rc_nonneg BC.amplitude_nonneg (by positivity) hRc $ fun j a ↦ le_trans (mapCoefficientPath_bound normalComponentMap_norm C.normal.orbit j a) $ BC.normal_bound j a).scalarProduct (hJ.derivative 0) scalarProject scalarProject_norm.le h0 (by positivity) $ by positivity).coarse_grade hR
    (by positivity) N n hN (by grind [tailGrades]) le_rfl).mono_amplitude h4
    $ (tailBase_absorption R H0 _ this N n).trans_eq' (by simp
                                                          left
                                                          ring)).smul _).mono_amplitude h4 $ le_of_eq $ by
      simp [abs_of_pos hk0]
      ring
  dsimp only
  unfold select
  split
  refine ((((linear_pressure_bounds (hG N le_rfl hN) (hT := hT) BC hRc).elim WordBound.add).of_path_eq $ map_add ..).remove_profile hT.le (by positivity) $ S.high_le_coarse N hN).mono_amplitude h0 ?_ |>.mono_shift hR (by positivity) $ by
    unfold highShift
    omega
  gcongr
  omega
  unfold termCost
  linarith [slowCost_nonneg BC]
  exact (wordBound_zero _ _ _).mono_amplitude h0 $ by positivity
  rcases sqrt_le_sqrt hk with h
  norm_num at h
  grw [← mul_sum, sum_attach, tailGrades, sum_geometric_Ico_le _ (by positivity) $ grade_ratio_le_half k _ hk hbase, mul_comm k, h, hcoef, hbase, hbase, mul_comm _ $ log k, ← rpow_def_of_pos hk0]
  simp [sqrt_eq_rpow, ← rpow_sub_one hk0.ne', ← rpow_mul_natCast hk0.le, ← rpow_add hk0, ← rpow_add_one hk0.ne']
  gcongr
  linarith
  linarith
theorem primaryRemainder_bound :
    WordBound (primaryRemainderField hT G hN ha hb k⁻¹) 6 (4*R)
      ((fixedVelocityGradeCost R S.H0 2+2)/k^2) 0 :=
  wordBound_evaluateRemainder hN hR S.H0_one_le BC.one_le_termCost hk hbase _
    (by simp_all [assembledVelocity, assemble_zero])
    (velocityGradeBounds hT G hG hR ha · |>.1)

end EulerPacketCylinderField.ProfileRegularity
namespace EulerPacketCylinderField.ProfileBudget
theorem zero_bound {r R A d hT g hg} {F : Field T r}
    (hR : 1 ≤ R) (hA : 0 ≤ A) (hr : ∀ (t : EvolutionInterval T) x θ, r (t,x,θ) = 0) :
    WordBound (normalized F hT g hg) 6 R A d :=
  (wordBound_of_zero (by simp [hr]) 6 R d).mono_amplitude (by linarith) hA

theorem time_back {T' hT hT' h b hb g hg R e r r'} {X : Field T' r} {Y : Field T r'}
    (hprofile : timeProfileChange b h = g) (H : WordBound (normalized X hT' g hg) 6 R 1 e) (he : r' = r) :
    WordBound (normalized Y hT b hb) 6 R 1 e := by
  subst_vars
  apply H.transfer

omit [CompleteSpace U] in
/-- Place the five transverse outputs on the packet interval alongside the bounded mean fields. -/
theorem of_wave (hT : 0 < T) {a support} (G : ProfileRegularity T hT.le support a)
    {v vt p V Vt hm Q hq he h g hg R j}
    {S : Scales _} (e : timeProfileChange (S.high j) h = g)
    (ht : TimeDerivative D.T_nn V Vt)
    (hv : a.high = v) (hC : a.corrector = D.curlCorrector v) (hp : a.highPressure = p)
    (w : @WaveGrades U _ _ D v vt V Vt hm p Q hq he g hg R $ highShift j)
    (m : PieceBound G.mean hT.le S .mean R j ∧ PieceBound G.meanDerivative hT.le S .mean R j) :
    ProfileBudget G S R j := by
  subst_vars
  exact ⟨w.velocity.transfer _, (w.derivative.of_path_eq (H := normalized (actualTimeDerivative hT ht) _ _ hg) rfl).transfer _, m.1, m.2, time_back rfl w.corrector hC,
    time_back rfl (w.correctorDerivative.of_path_eq (H := normalized (actualTimeDerivative hT $ slowCorrectorField_time _ _ hm ht) hT.le _ hg) rfl) $ hC ▸ rfl, w.pressure.transfer _⟩

open KnownTerm KnownPiece in
/-- Two known-piece profiles of total grade `p` multiply to at most the grade-`p` mean scale,
and to at most the high scale unless both pieces are means. -/
theorem profile_mul_le {K} [TopologicalSpace K] {S : Scales K} {p} k l i j (hk : i+j=p ∧ active k p i ∧ active l p j) t : let P := profile k S i t*profile l S j t
    P ≤ S.mean p t ∧ (meanOnly (slow k l) = false → P ≤ S.high p t) := by
  constructor
  on_goal 2 => intro hhigh
  all_goals cases k <;> cases l
  all_goals
    simp only [KnownPiece.profile]
    repeat grw [S.high_mono tsub_le_self t]
  any_goals first | exact (S.high_pos _ _).le | exact (S.mean_pos _ _).le
  any_goals cases hhigh
  all_goals
    simp [active, highScale] at hk ⊢
    have := S.H0_one_le
    have := S.growth_le t
    have := S.growth_pos t
    have key c (hc : c ≤ S.H0^2 := by nlinarith) : c*(meanScale S.H0 i*meanScale S.H0 j) ≤ meanScale S.H0 p := by
      unfold meanScale
      grw [hc, ← pow_add, ← pow_add]
      gcongr
      omega
    nlinarith [key 1, key (S.growth t^2)]

variable {M} in
open SpatialJetField KnownTerm KnownPiece CoefficientBudget in
theorem meanCore {R} {LM : Budget M 6 R} (WM : LM.GradeGuards) {O} {C : CoefficientData period M.T O} (BC : CoefficientBudget C) (hmean : O.meanSolve=meanSolve M) (hRc : sobolevCoefficientRadius LiftAxis BC.Rc ≤ R) (hcost : termCost BC ≤ R) {S support p} {a : ℕ → Profile} (hp : 2 ≤ p) {G : ∀ i < p, SourceProfile M support (a i)} (hG : ∀ i (hi : i < p), 1 ≤ i → ProfileBudget (G i hi) S R i) (hc0' : (a 0).corrector=0) (hB1 : (a 1).mean=0) (hA : ∀ i < p, ∀ (t : EvolutionInterval M.T) x θ, ⟪O.normal (t,x,θ), (a i).high (t,x,θ)⟫=0) :
    (∃ Q : Field M.T $ pressureGradient (step O p a).meanPressure,
      PieceBound Q M.T_nn S .mean R p) ∧
    (∀ H : SourceProfile M support $ step O p a,
      PieceBound H.mean M.T_nn S .mean R p ∧
      PieceBound H.meanDerivative M.T_nn S .mean R p) ∧
    ∃ HF : Field M.T $ highForce O p a,
      UnitProfileBound HF M.T_nn (S.high_pos p) R $ highForceShift p := by
  open EulerMeanPacketProvider.Budget EulerMeanPacketProvider.Forcing
    EulerMeanTimeContinuousTranslation EulerMeanTimeTranslation EulerCompactPath Classical in
  rcases period_pos.out with hP0
  rcases M.T_pos with T0
  rcases T0.le with T1
  rcases termCost_nonneg BC with hc
  let F := prefixFields G
  let J := F.pieceJet O
  let V := G (p-1) $ by omega
  rcases corrector_time V with Vc
  let VP := V.pressure
  rcases radius_bounds LM with ⟨hR, hR2⟩
  rcases le_trans zero_le_one hR with h0
  have piece k i :
      UnitProfileBound (J k i).field T1 (profile_pos k S i) R (shift k i) := by
    by_cases hi : active k p i
    cases k
    apply (hG i hi.2 hi.1).high.of_raw_eq
    rotate_left
    apply (hG i hi.2 $ by
      cases hi
      omega).mean.of_raw_eq
    rotate_left
    apply (hG (i-1) (by
      cases hi
      omega) $ by
      cases hi
      omega).corrector.of_raw_eq
    rotate_left
    apply zero_bound hR zero_le_one
    all_goals simp [KnownPiece.raw, profile, hi, jet, slicedJet]
  let TF k i j : Field M.T (raw k O p a i j) := by
    cases k
    all_goals refine .select _ ?_ $ .zero _
    exact linearPart C.strain _ _ T0 Vc _ C.interval_eq
    exact slowPressure C.inverse _ VP
    exact slowAdvection C.inverse (J _ i) $ J _ j
    all_goals exact fastAdvection C.normal (J _ i) $ J _ j
  let pairs : KnownTerm → _
    | .slow l r => some (0,l,r)
    | .fastMeanHigh => some (1,.mean,.high)
    | .fastMeanCorrector => some (1,.mean,.corrector)
    | .fastCorrectorHigh => some (1,.corrector,.high)
    | .fastCorrectorCorrector => some (1,.corrector,.corrector)
    | _ => none
  let shift k i j :=
    match pairs k with
    | none => if i=0 ∧ j=0 then highShift (p-1) else 0
    | some (d,l,r) => if i+j=p+d ∧ active l p i ∧ active r p j then shift l i+shift r j+1 else 0
  have K k i j {b} (hprofile : match pairs k with
      | none => ∀ t, S.high (p-1) t ≤ b t
      | some (d,l,r) => i+j=p+d ∧ active l p i ∧ active r p j → ∀ t, profile l S i t*profile r S j t ≤ b t) hb : WordBound (normalized (TF k i j) T1 b hb) 6 R (termCost BC/2) $ shift k i j := by
    rcases (hG (p-1) (by omega) $ by omega).linear_pressure_bounds (hT := T0) BC hRc with ⟨hlinear, hpressure⟩
    cases k
    all_goals
      simp only [shift, pairs]
      split_ifs with h
      swap
      apply zero_bound hR $ by positivity
      simp only [KnownTerm.raw, jet, KnownPiece.raw]
      split_ifs <;> simp_all [slicedJet_zero']
    apply ((hlinear.enlargeProfile _ b hb hprofile).of_raw_eq _).mono_amplitude h0
    rotate_left 2
    apply ((hpressure.enlargeProfile _ b hb hprofile).of_raw_eq _).mono_amplitude h0
    rotate_left 2
    apply ((slow_bound BC _ _ _ _ _ hb (piece _ i) (piece _ j) h0 hRc $ hprofile h).of_raw_eq _).mono_amplitude h0
    any_goals apply ((fast_bound BC _ _ _ _ _ hb (piece _ i) (piece _ j) h0 hRc $ hprofile h).of_raw_eq _).mono_amplitude h0
    all_goals first
      | unfold termCost
        linarith [multiplierCost_nonneg BC, slowCost_nonneg BC, fastCost_le_slowCost BC]
      | simp [KnownTerm.raw, h]
  rcases (G · · |>.mean_angle) with hB
  have KF (t : EvolutionInterval M.T) x θ : knownForce O p a (t,x,θ) = -∑ q ∈ knownTermIndices p, raw q.1 O p a q.2.1 q.2.2 (t,x,θ) := by
    have HT i : ⟪O.normal (t,x,θ), (jet .high O p a (t,x,θ) i).1⟫ = 0 := by
      unfold jet KnownPiece.raw
      split_ifs with hi
      exact hA _ hi.2 ..
      simp [slicedJet]
    have kj z i : knownJets O p a z i = jet .high O p a z i + jet .mean O p a z i + jet .corrector O p a z i := by
      rcases i with _ | _ | i
      all_goals simp (disch := omega) [ite_eq_left, knownJets, history, velocityJet, jet, KnownPiece.raw, active, slicedJet_zero', hc0', hB1]
      split_ifs
      any_goals omega
      all_goals
        subst_vars
        simp [slicedJet_zero']
    simp [knownTermIndices, sum_product, Finset.univ, Fintype.elems, sum_sigma, KnownTerm.proxyTypeEquiv, knownForce, nonlinearGrade, kj, KnownTerm.raw, ite_and, EulerFiniteGrades.convolution, ite_add_zero, sum_add_distrib, fastAdvection_tangent_left _ _ (HT _), fastAdvection_angleConstant_right _ _ $ (F.meanPiece_angleIndependent hB t x).angular _]
    abel
  have MD (t : EvolutionInterval M.T) x θ : meanForce O p a (t,x,θ) = -∑ q ∈ knownTermIndices p, angleMean period (raw q.1 O p a q.2.1 q.2.2) (t,x,θ) := by
    simp [meanForce, EulerPacketProfileRecursion.angleMean, C.period_eq, KF, intervalIntegral.integral_finsetSum fun (q : KnownTermIndex) _ ↦ ((TF q.1 q.2.1 q.2.2).raw_angle_continuous t x).intervalIntegrable 0 period, smul_sum]
  let GM := choice ⟨F.meanForcing M C (by omega) _ Vc VP⟩
  rcases (congrFun hmean _).trans $ meanSolve_of_admissible M ⟨GM⟩ with hs
  rcases congrArg fst hs with e
  have hsh k i j : shift k i j ≤ highForceShift p - 1 ∧ (zeroMean k = false → shift k i j ≤ meanForceShift p - 1) := by
    cases k
    iterate 2 all_goals try cases ‹KnownPiece›
    all_goals simp only [shift, pairs, KnownPiece.shift]
    all_goals split_ifs with h
    all_goals
      try simp only [active] at h
      delta highForceShift highShift meanForceShift meanShift
      simp [zeroMean]
    all_goals omega
  have FA {ι} s f (W : ∀ i : ι, Field M.T $ f i) {b} hb {d} (hW : ∀ i ∈ s, WordBound (normalized (W i) T1 b hb) 6 R BC.termCost $ d-1) (hcount : #s ≤ #(knownTermIndices p).insertNone := by simp) (hd : 25*p ≤ d := by
      delta meanForceShift meanShift highForceShift highShift
      omega) : UnitProfileBound (finsetSum s f W) T1 hb R d :=
    .of_path_eq (fun n ↦ le_trans (wordBound_finsetSum _ hW n) $ by simpa [mul_comm BC.termCost] using finite_cost_absorbed _ hc hcost _ n (by omega) $ le_trans hcount $ by simp [knownTermIndices, show Fintype.card KnownTerm = 15 from rfl]; nlinarith only [hp, hd]) $ map_sum ..
  have hFm : UnitProfileBound GM.toCylinderField T1 (S.mean_pos p) R (meanForceShift p) :=
    ((FA (knownTermIndices p)
    _ (fun q ↦ (TF q.1 q.2.1 q.2.2).angleMean) (S.mean_pos p) fun ⟨k,i,j⟩ _ ↦ by
      cases hz : zeroMean k
      exact ((K k i j (by
        cases k
        all_goals first | contradiction | intro h t | exact fun t ↦ (S.high_le_coarse _ (by omega) t).trans $ pow_le_pow_right₀ S.H0_one_le $ by omega
        exact (profile_mul_le _ _ i j h t).1
        all_goals refine (profile_mul_le .high _ (i-1) j ?_ t).1
        all_goals
          simp [active] at h ⊢
          omega) $ S.mean_pos p).normalized_angleMean _).mono_amplitude h0 (half_le_self hc) |>.mono_shift hR hc $ (hsh k i j).2 hz
      apply zero_bound hR hc
      intro t x θ
      cases k
      all_goals cases hz
      all_goals by_cases h : i+j=p+1
      all_goals simp [EulerPacketProfileRecursion.angleMean, KnownTerm.raw, h, jet, mean_primary_integral_zero C.normal (F.piece _ j) _ (mean_angle hB i) t x]).normalized_neg _).of_raw_eq $ by simp [MD]
  let μ := meanScale S.H0 p
  have hmu : 0 < μ := pow_pos S.H0_pos _
  rcases costs_nonneg LM with ⟨v0,t0,p0,q0⟩
  let Q := (M.frameCoefficient.adjoint.multiply GM.pressureForceForcing.toCylinderField).congr GM.pressureGradient_eq
  have restore {r} {X : Field M.T r} {A} (hA : 0 ≤ A) (hAR : A ≤ R)
      (h : WordBound X 6 R (μ*A) $ meanForceShift p+3) :
      PieceBound X T1 S .mean R p :=
    ((h.smul μ⁻¹).transfer _).absorb_amplitude_to
      hR (by positivity) (by simpa [abs_of_pos hmu, hmu.ne'] using hAR) $ by
        unfold meanForceShift meanShift
        omega
  let NM := GM.vectorCylinderField.congr fun _ _ _ ↦ congrFun e _
  let dir := fst ℝ Space ℝ ∘ standardDirection
  let A0 := period⁻¹ * sqrt period * μ
  have hpos : 0 < A0 := by positivity
  let c := A0⁻¹
  let H := GM.smul c
  have hNorm n b : block dir 6 (pathTranslation M.T · H.path) n b ≤ majorant R (meanForceShift p) n := by
    simpa [H, Forcing.smul] using block_normalize_bound dir 6 _ GM.path_orbit A0 hpos R 1 _ n b (by
      rcases spatialEmbeddingPath_orbit GM.path_orbit with ho
      rcases pathMean_block_bound standardDirection 6 ho n (b,0) with h
      rw [path_block_constant standardDirection 6 _ ho] at h
      conv_lhs at h => simp only [spatialEmbeddingPath_translation, show ∀ p, pathMean (spatialEmbeddingPath M.T p) = p from fun p ↦ ContinuousMap.ext fun t ↦ mean_embedding _]
      dsimp only [A0]
      exact le_trans (block_comp_right _ _ 6 GM.path_orbit n (b,0)).ge $ le_trans h $ (mul_le_mul_of_nonneg_left (hFm.remove_profile T1 hmu.le (fun _ ↦ le_rfl) n) $ by positivity).trans_eq $ by ring)
  rcases
    EulerMeanSourceTimeSobolev.source_time_block_bounds dir (le_trans (norm_fst_le _) $ standard_norm_TransversePacketJoinedBounds ·)
      H LM.toSobolevData _ (fun n b ↦ by
        rw [show (timeTranslation M.T · H.lp) = pathLpOperator T1 ∘
          (pathTranslation M.T · H.path) from funext fun x ↦
            pathLp_map ..]
        grw [block_comp_clm_le H.path_orbit n b, pathLpOperator_norm_sqrt, hNorm, forcing_time LM]
        all_goals first | apply majorant_nonneg R h0 | apply block_nonneg)
      fun n b ↦
        le_trans (hNorm n b) $ le_mul_of_one_le_left (majorant_nonneg R h0 ..) $ forcing_one LM with ⟨b1, b2, b3⟩
  have lift {r} (X : Forcing M r) {C e f}
      (h : ∀ n a, block dir 6 (pathTranslation M.T · f) n a ≤ C*majorant R e n)
      (he : f = c • X.path := by simp only [vectorForcing, vectorDerivativeForcing, pressureForceForcing, ofOrbitPath, velocityPath, EulerMeanPacketProvider.Forcing.derivativePath, pressureForcePath, EulerMeanVariationalInverse.pressurePath, coordinateVelocityPath, EulerMeanPacketProvider.Forcing.lp, pathLp_smul,
        H, Forcing.smul, EulerContinuousGramAcceleration.accelerationPath, map_smul, ← smul_comm c (2 : ℝ), ← smul_sub, smul_add]) :
      WordBound X.toCylinderField 6 R (μ*C) e := fun n ↦ by
    subst he
    simp only [toCylinderField, ofLifted, spatialEmbeddingPath_translation]
    refine le_trans (block_comp_clm_le (X.path_orbit.comp contDiff_fst) n 0) $ le_of_le_of_eq (mul_le_mul
        (le_trans norm_compLeftContinuous_le embedding_norm)
        (le_of_eq_of_le (block_comp_right standardDirection (fst ℝ Space ℝ) 6 X.path_orbit n 0) $ block_restore_bound (by simpa using X.path_orbit.const_smul c) hpos.le (fun b ↦ by simp [c, smul_inv_smul₀ hpos.ne']) n 0 $ h n 0)
        (block_nonneg ..) $ sqrt_nonneg period) ?_
    dsimp [A0]
    field_simp
    simp [hP0.le]
  have h1 := restore v0 WM.velocity $ (lift GM.vectorForcing b1).mono_shift hR (by positivity) $ by omega
  refine ⟨⟨Q.congr fun _ _ _ ↦
    congrFun (congrArg pressureGradient $ congrArg snd hs) _, restore q0 WM.pressureGradient fun n ↦ le_of_le_of_eq ((lift GM.pressureForceForcing (C := LM.pressureAmplitude) b3).multiply M.frameCoefficient.adjoint _ _ LM.coefficient_radius_nonneg LM.CF_nonneg (by positivity) hR2 (M.frameCoefficient.adjoint_bound fun n ↦ M.F.norm_iteratedFDeriv_translation_le n _ (mul_nonneg LM.CF_nonneg $ majorant_nonneg _ LM.coefficient_radius_nonneg 0 n) $ LM.frame_bound n) n) $ by
      unfold pressureGradientCost
      ring⟩,
    fun _ ↦ ⟨time_back (h := rfl) rfl h1 e,
    (restore (X := actualTimeDerivative (V := NM) T0 GM.vectorCylinderField_time) t0 WM.derivative $ lift GM.vectorDerivativeForcing b2).transfer _⟩,
    F.highForce C hp T0 _ Vc VP NM, ?_⟩
  refine ((FA (knownTermIndices p).insertNone
    (fun | some (_,_,_) => _ | none => _)
    (fun
      | none => fastAdvection C.normal (ofField O.interval NM) $ ofField O.interval $ F.high 1 hp
      | some (k,i,j) => .select k.meanOnly (.zero _) (TF k i j).highPart) (S.high_pos p)
    ?_).normalized_neg _).of_raw_eq ?_
  rintro (_|⟨k,i,j⟩) _
  exact (fast_bound BC (ofField _ NM) (ofField _ $ F.high 1 hp) _ _ _ _ h1
    (hG 1 hp le_rfl).high h0 hRc $ by simp [highScale, meanScale, mul_comm]).mono_amplitude h0 (le_trans BC.fastCost_le_slowCost BC.slowCost_le) |>.mono_shift hR hc $ by
    delta highShift meanShift highForceShift
    omega
  cases hm : meanOnly k
  rcases (K k i j (by
    cases k
    all_goals first | exact S.high_mono tsub_le_self | intro h t
    exact (profile_mul_le _ _ i j h t).2 hm
    all_goals first
      | apply le_of_eq
        simp [highScale, meanScale, profile]
        rw [mul_left_comm,← pow_add]
        congr 2
        simp [active] at h
        omega
      | refine (profile_mul_le .mean .high i (j-1) ?_ t).2 rfl
      | refine (profile_mul_le .high _ (i-1) j ?_ t).2 rfl
    all_goals
      simp [active] at h ⊢
      omega) $ S.high_pos p).mono_shift hR (by linarith) (hsh k i j).1 with H
  exact ((H.add $ (H.normalized_angleMean _).normalized_neg _).of_raw_eq $ by simp [hm, sub_eq_add_neg]).mono_amplitude h0 $ by linarith
  exact zero_bound hR hc $ by simp [hm]
  intro t x θ
  congr 1
  simp [highForce, KF, MD, sub_eq_add_neg, meanResult]
  rw [neg_add_eq_sub, ← sum_sub_distrib, ← sum_neg_distrib]
  congr! 1 with ⟨_|_|⟨_|_|_, _|_|_⟩⟩
  all_goals simp [meanOnly, sub_eq_add_neg]
  simp [EulerPacketProfileRecursion.angleMean, KnownTerm.raw, EulerPacketPointJets.slowAdvection, (F.meanPiece_angleIndependent hB t x).value, (F.meanPiece_angleIndependent hB t x).spatial, C.inverse.raw_eq, hP0.ne']
end EulerPacketCylinderField.ProfileBudget
end
-- Merged_PacketForwardCommonRadius
/-! One finite source radius accommodates the zero-history primary, every
forced direct-forward grade, the mean solve and the nonlinear coefficients.
Neither the positive packet amplitude nor the recursive grade enters it. -/

namespace EulerPacketForwardCommonRadius

open EulerPacketCommonRadius (baseRadius)

variable {Tc O} {C : CoefficientData period Tc O}
  {DM Rm} (M : Budget DM 6 Rm)
  [CompleteSpace U]
  {D : Data U} (L : Budget D LiftAxis 6)
  (N) (CB : CoefficientBudget C)
  (terminalCost extra)

def commonRadius  :=
  baseRadius M CB L.R+L.gradeRadius N 1+
    L.gradeRadius N terminalCost+max 0 extra

theorem commonRadius_bounds :
    let r := commonRadius M L N CB terminalCost extra
    Rm ≤ r ∧ L.R ≤ r ∧ CB.termCost ≤ r ∧ sobolevCoefficientRadius LiftAxis CB.Rc ≤ r ∧
    M.velocityCost ≤ r ∧ M.derivativeCost ≤ r ∧ M.pressureGradientCost ≤ r ∧
    L.gradeRadius N 1 ≤ r ∧ L.gradeRadius N terminalCost ≤ r ∧ extra ≤ r := by
  unfold commonRadius baseRadius Budget.gradeRadius
  grind [L.radius_one, CB.termCost_nonneg, CB.Rc_nonneg, M.costs_nonneg, M.radius_bounds, le_max_right, le_max_left, coefficientRadius_eq]

end EulerPacketForwardCommonRadius

-- Merged_PacketForwardRadiusPolynomial
namespace EulerPacketForwardRadius
/-! The direct-forward source radius and its literal common-radius
enlargement obey the same fixed polynomial envelope as the joined branch.
The homogeneous growth constant is arbitrary and remains an input. -/

open EulerPacketForwardCommonRadius EulerTransversePacketForward.Budget

variable [CompleteSpace U]
  {D : Data U} (L : Budget D LiftAxis 6)
  {M Rm Tc O}
  {C : CoefficientData period Tc O}
  (LM : Budget M 6 Rm)
  (N) (BC : CoefficientBudget C)
  (δ) (ξ : U)

def canonicalRadius :=
  commonRadius LM L N BC
    (terminalWordCost δ ξ) $ wordRadius LiftAxis δ

theorem canonicalRadius_le_envelope  W (hd : 0 < δ)
    (H : CommonPrimitives LM N BC δ ξ L.Rc L.C₀ L.C₁ L.Ri W) :
    canonicalRadius L LM N BC δ ξ ≤ radiusEnvelope W := by
  rcases H.cost_bounds hd with ⟨_, hj, hterminal⟩
  rcases zero_le_one.trans H.one with hW0
  cases H
  rename_i _ _ o _ r f g i nr nc ni _ _ _ _ _ _ _ _
  have hgrade c (hc0 : 0 ≤ c) :=
    (wave_bounds N W hW0 nr nc ni L.commonCost_nonneg zero_le_one (by
      have := L.cost_nonneg.1
      unfold commonCost velocityCost derivativeCost at *
      linarith [common_cost_le L.Rc_nonneg (inverseRadius_bounds D.frameLower_pos L.Rc_nonneg L.forward_inverse).1 L.C₀_nonneg L.C₁_nonneg
        le_rfl r i f g le_rfl $ by linarith]) le_rfl).2 o hW0 hc0
  have : W+16*jetEnvelope W ≤ requiredEnvelope W := by
    unfold requiredEnvelope
    nlinarith [weakEnvelope_nonneg W hW0, strongEnvelope_nonneg W hW0, forwardEnvelope_nonneg W hW0]
  unfold canonicalRadius commonRadius EulerPacketCommonRadius.baseRadius radiusEnvelope jetEnvelope gradeRadius pressureAmplitude wordRadius jetRadius at *
  grind [hgrade _ $ mul_nonneg (wordCost_nonneg ..) $ norm_nonneg ξ, mul_le_mul_of_nonneg_left hterminal $ gradeEnvelope_nonneg W hW0, two_mul_le_add_sq W 1, coefficientRadius_eq]

end EulerPacketForwardRadius
-- Merged_PacketJoinedResidualBounds
theorem EulerPacketCylinderField.Field.changeTime_apply {T T' raw}
    (G : Field T raw) (h : T = T') (t : EvolutionInterval T) :
    changeTime G h ⟨t, h ▸ t.2⟩ = G t := by
  cases h
  rfl

def EulerPacketCylinderField.pullField {T F hT S a} (A : MatrixCoefficient T F) (W : ∀ p, ProfileRegularity T hT S $ a p) (ha : a 0 = 0) N κ : Field T fun z ↦ F z $ fieldSum (N+1) κ (assembledVelocity N a) z :=
  (finsetSum (range N) _ fun i ↦ (A.multiply $ ((W $ i+1).high.smul $ κ^(i+1)).add $ (W $ i+1).corrector.smul $ κ^(i+2)).add $ (A.multiply (W $ i+1).mean).smul $ κ^(i+1)).congr $ by
    intros
    have : evaluate _ κ (assembledVelocity N a) = _ := evaluate_assemble ..
    simp_all [funext_iff, evaluate, fieldSum, sum_range_succ', smul_sum, smul_smul, sum_add_distrib, pow_succ']
    abel

section
open Classical EulerTransversePacketPrimary
variable (M : Data) [CompleteSpace U] (D : Data U) (hTime : M.T = D.T) {R : ℝ}
def EulerPacketCylinderField.forwardCoefficientBudget (NB : NormalBudget D 6 R) :
    CoefficientBudget $ sourceCoefficientData M (.zero D) hTime := by
  cases M
  cases hTime
  have r := NB.Rc_nonneg
  have c := NB.C_nonneg
  exact ⟨_, _, r, c, tb r c NB.inverse_bound, tb r c NB.strain_bound, tb r c NB.normal_bound⟩

variable {D} (hT : M.T = D.T) {τ} {hTau : 0 < τ} {htT : τ < D.T} (B : InitialHistory D hTau htT)
namespace EulerPacketCylinderField
variable (Y I Iprimary : InitialData D) (primary) (hprimary : SourceProfile M D.support primary) (p) (hp : 2 ≤ p)

def joinedSourceOperators :=
  { sourceOperators M (.zero D) with highSolve := highSolve B }

def joinedSourceCoefficientData (hT : M.T = D.T) :
    CoefficientData period M.T (joinedSourceOperators M B) :=
  { sourceCoefficientData M (.zero D) hT with }

def joinedCoefficientBudget (NB : NormalBudget D 6 R) :
    CoefficientBudget $ joinedSourceCoefficientData M B hTime :=
  { forwardCoefficientBudget M D hTime NB with }

def joinedTerminalPrimary :=
  primaryProfile (joinedSourceOperators M B)
    (primaryWave htT B Y).vector (primaryWave htT B Y).scalar

def joinedWaveRegularity {raw} {G : Forcing D raw} (W : Wave τ hTau htT G) :=
  ofWave (O := joinedSourceOperators M B) rfl
    W.vectorField W.vectorDerivativeField W.scalarGradientField W.scalar_smooth W.vectorField_time
    W.vector_mean_zero W.velocityPath_supported W.scalar_zero_outside

def joinedTerminalPrimaryWitness :
    SourceProfile M D.support $ joinedTerminalPrimary M B Y :=
  (joinedWaveRegularity M B $ primaryWave htT B Y).changeTime hTime.symm M.T_nn

variable {M B Y} in
include hTime in
theorem joinedTerminalPrimary_tangent (t : EvolutionInterval M.T) x  θ :
    ⟪D.normalField (t,x,θ), (joinedTerminalPrimary M B Y).high (t,x,θ)⟫=0 :=
  Wave.vector_tangent _ ⟨t, hTime ▸ t.2⟩ x θ

include hT in
theorem source_mean_initial_zero (hL : M.L=0)  p  x  θ :
    (sourceProfiles M I Iprimary p).mean (0,x,θ) = 0 := by
  iterate 2
    cases ‹ℕ›
    simp [sourceProfiles, homogeneousPrimary, primaryProfile]
  rw [source_step hT I le_add_self]
  refine congrFun (Measure.eq_of_ae_eq ((Forcing.initial_vector_ae _ θ).trans ?_)
    ((Forcing.vector_spatial_smooth _ 0).continuous.comp $ by fun_prop) continuous_const) x
  simp_all
  exact AEEqFun.coeFn_zero

def joinedSourceProfiles :=
  profiles (joinedSourceOperators M B) primary

variable {primary} in
def joinedSourceProfileWitness :
    SourceProfile M D.support $ joinedSourceProfiles M B primary p :=
  profileTower M D hT (joinedSourceCoefficientData M B hT) rfl
    (fun G ↦ by simpa only [joinedSourceOperators, highSolve_eq B G] using!
      joinedWaveRegularity M B $ wave htT B G) hprimary p

variable {M primary p B} in
theorem jsolve :
    let W i (_ : i < p) := joinedSourceProfileWitness M hT B hprimary i
    let C := joinedSourceCoefficientData M B hT
    let G := HF hT C rfl W hp
    let H := MF C W hp
    let F := choice ⟨H⟩
    profiles (joinedSourceOperators M B) primary p =
      ⟨(wave htT B G).vector, F.vector, D.curlCorrector (wave htT B G).vector, (wave htT B G).scalar, F.scalar⟩ := by
  intros
  exact realizedProfileStep M hp ‹_› rfl $ highSolve_eq ..

variable {M B Y} in
include hT in
theorem joinedSource_high_tangent_all p (t : EvolutionInterval M.T) x θ :
    ⟪D.normalField (t,x,θ), (joinedSourceProfiles M B (joinedTerminalPrimary M B Y) p).high (t,x,θ)⟫ = 0 := by
  rcases p with _ | _ | p
  all_goals simp [joinedSourceProfiles, jsolve hT $ joinedTerminalPrimaryWitness M hT B Y]
  all_goals apply Wave.vector_tangent _ ⟨t, hT ▸ t.2⟩
omit [CompleteSpace U] in
variable {M} in
open EulerPacketPeriodicPotential EulerPacketConstructedPiola QuotientAddGroup EulerCylinderClassicalSolenoidal EulerMeanCylinderSolenoidal EulerLiftedCurl Submodule Data Function Lp in
theorem pullField_mem (A : SourceCoefficientAgreement M D) N {κ} {t : EvolutionInterval M.T} {Ξ : Space → Space} (hX' : ContDiff ℝ ∞ Ξ)
    (hF : ∀ x, fderiv ℝ Ξ x = D.F ⟨t, hT ▸ t.2⟩ x)
    (hdet : ∀ x, (operatorMatrix $ D.F ⟨t, hT ▸ t.2⟩ x).det = 1) {a : ℕ → Profile} {F : MatrixCoefficient M.T $ rawInverse D}
    {W : ∀ i, SourceProfile M D.support (a i)} (hzero : a 0 = 0)
    (ht : ∀ i x θ, ⟪D.normalField (t,x,θ), (a i).high (t,x,θ)⟫ = 0)
    (hs : ∀ i, let b := a (i+1)
      b.corrector = D.curlCorrector b.high ∧
      (∀ x, (∫ θ in 0..period, b.high (t,x,θ)) = 0) ∧
      ∀ x, divergence (fun y ↦ M.inverseFrame (t,y,0) $ b.mean (t,y,0)) x = 0) :
    pullField F W hzero N κ t ∈ divergenceFreeSpace κ D.m₀ := by
  cases M
  cases hT
  simp_all [pullField, Field.congr, finsetSum, ofLifted, normalField, raw_eq (W _).high]
  apply sum_mem
  intro i _
  rcases (hs i).2.1 with hm
  let V := W $ i+1
  apply add_mem
  refine ext ((pointField_ae (orbit _) t).trans $ .trans (ae_of_all _ fun ⟨x,q⟩ ↦ induction_on q fun θ ↦ ?_) (pairLp_ae κ _ Ξ _ hX' (.intro (D.support_compact.prod isCompact_univ) fun ⟨y,q⟩ hy ↦ induction_on q fun θ ↦ by simp_all [← raw_eq, high_zero V]) (deformationEquiv D _) (D.normal.smooth _) (ne_zero_of_norm_ne_zero $ m₀_unit D ▸ one_ne_zero) (pointField_smooth _ t) hm hF hdet (fun ⟨x,q⟩ ↦ induction_on q $ ht _ x) $ i+1).symm) ▸ smul_mem _ _ fun q hq ↦ by simp_all [piolaLiftedCurlLp, liftedCurlLp, inner_add_right, gradient_curl_pairing]
  simp_all [curlCorrector, rawPotential, ← (by simpa [coveringMap, coveringPotential, localFieldLift, ← raw_eq] using field_cover (D.normal t) _ (pfCont t) hm), coverField_fderiv, ← raw_eq, rawInverse]
  rfl
  apply smul_mem
  rcases ((F.multiply V.mean).raw_smooth t).comp $ contDiff_prodMk_left 0 with hs
  refine mem_of_classical κ _ _
      ((pointField_ae (orbit _) t).trans $ ae_of_all _ fun ⟨x,q⟩ ↦ induction_on q fun θ ↦ by simp [← raw_eq, rawInverse, mean_angle V])
      (by
        intro
        apply hs.comp
        fun_prop)
      $ lift_classical_divergence κ _ _ hs $ by simp_all [rawInverse, inverseFrame, A.inverse, comp_def]









-- Merged_PacketInitializedBounds

structure PressureBudget (T hT m)
    (a : Profile) (S R p) where
  mean : Field T $ pressureGradient a.meanPressure
  angular : Field T fun z ↦ (pressureJet a.highPressure z).2 angleDirection • m
  mean_bound : mean.PieceBound hT S .mean R p
  angular_bound : angular.PieceBound hT S .high R p

end EulerPacketCylinderField

namespace EulerPacketTerminalDatum
variable {δ : ℝ} (hd' hd : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support) (α : ℝ) (Cagree : SourceCoefficientAgreement M D) (N) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)

def initializedProfiles :=
  joinedSourceProfiles M B
    $ joinedTerminalPrimary M B $ initialData D hd' (α • ξ) hs

def initializedProfileWitness p :
    SourceProfile M D.support $ initializedProfiles M B hd' ξ hs α p :=
  joinedSourceProfileWitness M hT B
    (joinedTerminalPrimaryWitness M hT B $ initialData D hd' (α • ξ) hs) p

open EulerPacketCoordinates

def initializedNormalizedField :=
  coordinateField D ((velocityField M.T_pos
    (fun i (_ : i ≤ N) ↦ initializedProfileWitness M hT B  hd' ξ hs α i)
    k⁻¹).changeTime hT) k

def initializedNormalizedResidualField :=
  let C := joinedSourceCoefficientData M B hT
  let Y0 := initialData D hd' (α • ξ) hs
  let J := joinedTerminalPrimaryWitness M hT B Y0
  let W := initializedProfileWitness M hT B  hd' ξ hs α
  let E := residualCore M D _ Cagree N hN k⁻¹ (by positivity) C W fun t x θ ↦
    ⟨joinedTerminalPrimary_tangent hT .., by simpa [sourceOperators, hT] using (primaryWave htT B Y0).jet_equation ⟨t, hT ▸ t.2⟩ x θ,
      fun p _ _ ↦ joinedSource_high_tangent_all hT .., fun p hp _ ↦ by
      erw [jsolve hT J hp]
      convert (wave htT B _).jet_equation ⟨t, hT ▸ t.2⟩ x θ using 1
      simp_all [sourceOperators]
      rfl⟩
  let a := initializedProfiles M B hd' ξ hs α
  (((C.inverse.multiply E).smul k).changeTime hT).congr
    (raw' := normalizedResidual D k (fieldSum (N+1) k⁻¹ $ assembledVelocity N a)
      $ fieldSum (N+1) k⁻¹ $ assembledPressure N a) $ by
    intros
    simp_all
    rfl

def initializedCorrectionData :=
  correctionDataOfFields D k⁻¹
    (by rw [abs_of_pos]; all_goals bound)
    (initializedNormalizedField M hT B  hd' ξ hs α N k)
    $ initializedNormalizedResidualField M hT B  hd' ξ hs α Cagree N hN k hk


open EulerElapsedTimePathGluing EulerCylinderDirichlet.Coefficients ProfileParity Data Forcing in
theorem initializedCorrectionParityData (eM : EvenData M)
    (hSym : ∀ x, -x ∈ D.support ↔ x ∈ D.support)
    (hF : ∀ t, Function.Even $ D.F t)
    (hDM : ∀ t, Function.Even $ D.M t)
    (hBH : ∀ t, Function.Even $ B.H t)
     Cagree N hN k hk :
    EulerCorrectionAssembly.ParityData
      (initializedCorrectionData M hT B  hd' ξ hs α Cagree N hN k hk) := by
  rcases sourceCoefficientEven M D (.zero D) hF hDM with E
  have hR : HistoryEigenspaces B.coefficients reflection.toContinuousLinearMap reflection.toContinuousLinearMap (-1) := by
    apply (intertwine_all ..).2 rfl
    all_goals
      intros
      apply symm $ reflection_fullOperator ..
      simp [HistoryData.coefficients]
    iterate 2
      apply frame_even _ hF
      intro
      show D.frameDerivative _ _ = D.frameDerivative _ _
      ext
      simp [D.strain_equation, hF _ _, hDM _ _]
    apply hBH
  simp only [HistoryEigenspaces, neg_one_smul] at hR
  have parity {r G} {W : Wave τ hTau htT G} (hr : JointOdd _ r) (ho : W.Odd) :=
    responseParity hF hDM G W.vectorField hr
      (join_mem2 W.match_v W.match_v (fun _ u _ ↦ reflection u = -u) ho.1 $ velocityPath_reflection_neg _ W.I hSym (fun _ ↦ hF _) (fun _ ↦ hDM _) (hr $ tailInclusion _ hTau.le ·) ho.2)
      W.velocityPath_mean_zero
  let W := initializedProfileWitness M hT B  hd' ξ hs α
  let C := joinedSourceCoefficientData M B hT
  have H p (_ : p ≤ N) :=
    profileParityTower M D hT C rfl W { E with } eM (hT ▸ parity (.zero _) ((forall_and.1 $ hR.2 _ $ terminal_reflection δ hd' $ α • ξ).symm.imp_right (· _))) (fun G hh ↦ by
      simp [joinedSourceOperators, highSolve_eq B G]
      exact parity hh $ (forall_and.1 $ hR.1 _ $ reflectionOdd_of_raw (G := (G.initial ..).forcingField) (hh $ initialInclusion htT.le ·)).symm.imp_right (· _)) p
  exact ⟨metricTower_even D hF, linearTower_even D hF hDM, quadraticTower_odd D hF _,
    (reflectionOdd_of_raw (hT ▸ ((velocity_odd H _).matrix_apply _ E.inverse).smul k) · ▸ neg_neg _), by
      intro t
      erw [changeTime_apply _ hT ⟨t, by simp [hT]⟩, neg_eq_iff_eq_neg]
      exact ((reflectionOdd_of_raw $
        residualTail_odd M.T_pos (fun i _ ↦ W i) H C { E with } $ profiles_zero ..).multiply _ E.inverse).smul k _⟩

-- Merged_PacketJoinedPressureAssembly
/-! The literal initialized finite packet has a genuine pressure-gradient
Field in the closed lifted gradient space.  Both the mean and oscillatory
pieces come from the actual source inverses. -/

def initializedCoordinatePressureField hk :=
  let Y := initialData D hd (α • ξ) hs
  let J := joinedTerminalPrimaryWitness M hTime B Y
  let high {r} {G : Forcing D r} (X : Wave τ hTau htT G) : GradientWitness D.T k⁻¹ D.m₀ X.scalar :=
    .compact _ X.scalar_eq_pointField _ D.support_compact X.scalar_zero_outside
  pressureField D k hk $ GradientWitness.ofProfiles (O := joinedSourceOperators M B)
    (a := joinedTerminalPrimary M B Y) N k⁻¹ rfl (high $ primaryWave htT B Y) fun i hi ↦ by
    rw [jsolve hTime J hi]
    exact ⟨hTime ▸ Forcing.pressureGradientWitness _ k⁻¹ D.m₀, high _⟩

-- Merged_PacketInitializedResidualEquation
open EulerAllOrderDriftCorrection

def initializedApproximationResidual :
    ApproximationResidual D.T_pos
      $ initializedCorrectionData M hTime B  hd ξ hs α Cagree N hN k hk :=
  let Pa := initializedCoordinatePressureField M hTime B  hd ξ hs α N k $ by linarith
  ⟨Pa.toFieldTower, pressureField_mem D k (by linarith) _, approximation_hasDerivAt k (by linarith)
    $ changeTime_derivative hTime velocityField_time⟩

variable
  (L : Budget D τ _ htT B LiftAxis 6)
  (H : Budget L)
  (NB)
  (W : L.GradeGuards NB)
  {LM : Budget M 6 L.R}
  (WM : LM.GradeGuards)
  (BC : CoefficientBudget $ joinedSourceCoefficientData M B hT)
  (hRc : sobolevCoefficientRadius LiftAxis BC.Rc ≤ L.R) (hcost : BC.termCost ≤ L.R)
  (hd1 : δ ≤ 1) (ha' : 0 < α) (hR : wordRadius LiftAxis δ ≤ L.R)
  (WP : H.GradeGuards NB $ terminalWordCost δ ξ)
  (S : Scales $ EvolutionInterval M.T)
  (hgrowth : timeProfileChange S.growth hT=α • L.fullProfile)
include W WM hRc hcost hd1 ha' hR WP hgrowth
variable {M hT B hd' ξ hs α L H NB BC S} in
open EulerCylinderDirichlet.Coefficients in
theorem initialized_grade_budgets p (hp : 1 ≤ p) :
    ProfileBudget (initializedProfileWitness M hT B  hd' ξ hs α p) S L.R p ∧
    Nonempty (PressureBudget M.T M.T_nn D.m₀
      (initializedProfiles M B hd' ξ hs α p) S L.R p) := by
  open Wave HistoryData in
  let Y := initialData D hd' (α • ξ) hs
  let J := joinedTerminalPrimaryWitness M hT B Y
  rcases L.radius_bounds.1 with hR'
  unfold initializedProfiles joinedSourceProfiles
  induction p using Nat.strong_induction_on
  rename_i p ih
  rcases hp.lt_or_eq with hp | rfl
  rcases S.high_timeProfile_eq hT hgrowth p with hprofile
  let A := initializedProfileWitness M hT B  hd' ξ hs α
  rcases meanCore WM BC rfl hRc hcost hp (ih · · · |>.1) (by
    unfold initializedProfiles joinedSourceProfiles
    simp) (by
    unfold initializedProfiles joinedSourceProfiles joinedTerminalPrimary primaryProfile
    simp) fun i _ ↦ joinedSource_high_tangent_all hT i with ⟨⟨Q, hQ⟩, hM, _, hHF⟩
  let GH := HF hT (joinedSourceCoefficientData M B hT) rfl (fun i _ ↦ A i) hp
  rcases S.gradeFactor_pos ha' p with hc
  rcases ((hHF.normalized_changeTime hT D.T_nn
    (smul_profile_pos L.fullProfile_pos hc) hprofile).changeProfile _ L.fullProfile_pos hc.le $ by simp).transfer $ GH.forcingField.normalized _ _ L.fullProfile_pos with hf
  let WG := wave htT B GH
  rcases (pair_amplitude_bounds
    (fun F _ ↦ (wave htT B F).paths)
    (fun _ _ ↦ ⟨velocityPath_orbit _, derivativePath_orbit _⟩)
    (fun F H _ _ u h _ ↦ by
      have e : forcingPath (H.initial hTau htT.le) = u • forcingPath (F.initial _ _) := by
        simp_all [Forcing.initial]
        rfl
      apply paths_eq_smul h
      all_goals
        simp [wave, HistoryData.velocityPath, HistoryData.derivativePath, e, physicalVelocity, physicalDerivative, accelerationPath, pathLp_smul, EulerTransversePacketJoin.forwardInitial, coordinatePath, ← smul_add]
        try rfl)
    (fun F _ he _ ↦ L.unit F _ he)
    GH (.zero D) (by positivity) hf (by simpa [InitialData.zero] using (block_nonneg ..).trans $ hf ·)).elim (waveGradeBounds WG.vectorField WG.vectorDerivativeField
    WG.vector_mean_zero WG.scalar_eq_pointField NB hc hR'
    zero_le_one L.commonCost_nonneg W le_self_add
    (show _ ≤ highShift p by
      unfold highForceShift highShift
      omega)
    GH.path_orbit (by
      rw [one_mul]
      exact hf) · · rfl) with hw
  rcases (profiles_step _ hp).symm.trans $ jsolve (B := B) hT J hp with hj
  simp only [profiles_step p hp]
  rcases congrArg (angularPressure D.m₀ ·.highPressure) hj with eraw
  exact ⟨(of_wave M.T_pos (profiles_step p hp ▸ A p) hprofile WG.vectorField_time
      (hj ▸ rfl) (hj ▸ rfl) (hj ▸ rfl) hw $ hM _).of_profile_eq (profiles_step p hp).symm, Q,
    ((angularGradientField _ WG.scalar_eq_pointField _).changeTime hT.symm).congr fun _ _ _ ↦ congrFun eraw _, hQ,
    time_back hprofile hw.angular eraw⟩
  let WY := primaryWave htT B Y
  rcases (H.amp Y _ (mul_nonneg ha'.le WP.data_nonneg) 0 $ by
    simpa [OrbitBound, norm_smul, abs_of_pos ha', mul_assoc, mul_left_comm] using
      initialData_common_radius D δ hd' (α • ξ) hs standardDirection
        standard_norm_TransversePacketJoinedBounds 6 hd1 hR).elim (waveGradeBounds
    WY.vectorField WY.vectorDerivativeField
    WY.vector_mean_zero WY.scalar_eq_pointField NB ha' hR' le_rfl H.commonCost_nonneg
    WP le_rfl (show _ ≤ 20 by decide) (f := 0)
    (by simp [contDiff_const]) (by intro; simp) · · rfl) with hw
  rcases ContinuousMap.ext S.high_one ▸ hgrowth with e
  simp only [profiles_one]
  refine ⟨(of_wave M.T_pos J e WY.vectorField_time rfl rfl rfl hw ⟨?_, ?_⟩).of_profile_eq (profiles_one _ _).symm,
    (Field.zero _).congr ?_, (angularGradientField _ WY.scalar_eq_pointField _).changeTime hT.symm,
    ?_, time_back e hw.angular rfl⟩
  all_goals
    try apply zero_bound hR' zero_le_one
    simp [rawTimeDerivative, pressureGradient, pressureJet_zero, joinedTerminalPrimary, primaryProfile]
theorem initialized_profile_budgets p (hp : 1 ≤ p) :
    ProfileBudget (initializedProfileWitness M hT B  hd' ξ hs α p) S L.R p := by
  apply And.left
  apply initialized_grade_budgets <;> assumption

end EulerPacketTerminalDatum
end
-- Merged_PacketStageCorrectionBudgets


abbrev EulerTransversePacketProvider.Data.SpatialMap (D : Data U) := EvolutionInterval D.T → Space → Space

namespace EulerPacketCorrectionCoefficients
variable {D : Data U}

def _root_.EulerPacketCorrectionConstants.growth (Kc : CorrectionCoefficientBudget D) R H C :=
  growthCoefficient D Kc (2*velocity R H C) $ 12*velocity R H C*(4*R)

/-- Forward and joined stages give the same correction budget from their frame jets. -/
def stageBudget {R} (NB : NormalBudget D 6 R)
    {r a b} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : EulerPacketCorrectionPrimitive.JetBound D.F.field r a)
    (hG : EulerPacketCorrectionPrimitive.JetBound D.F₁.field r b) : CorrectionCoefficientBudget D := by
  refine' correctionCoefficientBudget D (max r NB.Rc) a b NB.C _ ha hb _
    (hF · · · |>.trans _)
    (hG · · · |>.trans _)
    (NB.inverse_bound · · · |>.trans _)
  all_goals bound [NB.C_nonneg, NB.Rc_nonneg, majorant_radius_mono]

open EulerPacketSourceFrequency

variable (Kc : CorrectionCoefficientBudget D)
  {z r : VectorField} (Z : Field D.T z) {E : Field D.T r}
  {R H C k : ℝ} (hk : 1 ≤ k) (hR : 0 ≤ R) (hC : 0 ≤ C)
open EulerCoefficientJetPressureBounds EulerSobolevTransport EulerVectorCylinder Lp EulerCylinderConstantMap ContinuousMap in
def stageAllOrderBudget
    (hZ : Z.WordBound 6 (4*R) (velocity R H C) 0)
    (hN : (Z.map $ normalComponentMap D.m₀).WordBound 6 (4*R) (normal R H C/k) 0)
    (hE : E.WordBound 6 (4*R) (exp $ -(7/10)*expansion k*log k) 0)
    (hdiv : ∀ t, Z t ∈ divergenceFreeSpace k⁻¹ D.m₀)
    (hX : 64 ≤ expansion k) (hlog : 1 ≤ log k)
    (hg : 12*growth Kc R H C*D.T ≤ smallPower k)
    (hd : 8*growth Kc R H C*D.T*drift R H C/initialRadius R Kc.M Kc.Rc ≤ smallPower k)
    (he : 8*growth Kc R H C*D.T/initialRadius R Kc.M Kc.Rc ≤ smallPower k) :
    EulerAllOrderDriftCorrection.Budget D.T_pos
      (correctionDataOfFields D k⁻¹ (abs_inv k ▸ inv_le_one_of_one_le₀ (hk.trans $ le_abs_self k)) Z E) := by
  have := velocity_nonneg H hR hC
  let g := growth Kc R H C
  let d := drift R H C
  let rho0 := initialRadius R Kc.M Kc.Rc
  have hk0 := zero_lt_one.trans_le hk
  have := drift_nonneg H hR hC
  have hg0 : 0 ≤ g*(d/k+delta (expansion k)) := by
    cases Kc
    unfold g growth growthCoefficient growthBudgetBase growthBudgetSlope metricAmplification inverseMetricFirstBound delta
    apply mul_nonneg (energyConstant_pos ..).le
    all_goals positivity [D.inverseBound_pos, sobolevEmbeddingConstant_nonneg 6]
  have := Kc.M_one_le
  choose hi0 hi4 him hir using initialRadius_bounds hR (by linarith) Kc.Rc_nonneg
  let E' := 2*exp (-(7/10)*expansion k*log k)
  have h1 : smallPower k ≤ √(expansion k) := by
    rw [smallPower, expansion, sqrt_eq_rpow, ← rpow_mul $ by positivity]
    gcongr
    norm_num [theta]
  have : √(expansion k) ≤ expansion k/8 := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  have := exp_monotone $ show 3*g*D.T - 7/10*expansion k*log k ≤ -√(expansion k) - log 8 by nlinarith [log_le_self $ Nat.ofNat_nonneg 8]
  have := (div_le_comm₀ hi0 hk0).1 $ le_trans hd $ rpow_le_self_of_one_le hk $ by norm_num [theta]
  have := (div_le_comm₀ hi0 $ exp_pos _).1 $ le_trans he $ le_trans h1 $ le_trans (le_add_of_nonneg_right zero_le_one) $ add_one_le_exp _
  let ρ : IccPath D.T ℝ :=
    ⟨fun t ↦ rho0-2*g*(d/k+delta (expansion k))*t.val, by fun_prop⟩
  have hb t : 0 < ρ t ∧ ρ t ≤ rho0 := by
    rcases t with ⟨t, _, _⟩
    simp_all [ρ, div_eq_mul_inv, exp_neg, delta]
    constructor <;> nlinarith
  choose hrho hb using hb
  have base s t r (hr : r ≤ 6) := le_trans (single_le_sum (f := boundLevel $ (metricTower D).jet s t)
      (fun k _ ↦ boundLevel_nonneg _) $ mem_range_succ_iff.2 hr) $
      le_trans (le_mul_of_one_le_left (sum_nonneg fun k _ ↦ boundLevel_nonneg _) $ one_le_pow₀ one_le_two) $
        by simpa [EulerH6Pressure.coefficientBlock] using Kc.metric s t 0
  have := normal_nonneg H hR hC
  have := Kc.Rc_nonneg
  let A := (inverseMetricPaths D).1
  let At := (inverseMetricPaths D).2
  refine' ⟨⟨A.toCoefficientTower.coefficient, smoothCoefficient_operator_continuous .., fullPathMap At,
      fun t ht ↦ by
        erw [show metricOperatorPath .. = fullPathMap _ from ContinuousMap.ext $ smoothCoefficient_operator _ A.orbit, extendPath, projIcc_of_mem _ $ Ioo_subset_Icc_self ht]
        exact (fullPath_hasDerivWithinAt _ _ A.path At (hasDerivWithinAt_gram _ _ _ _ $ D.frame_time · · ·) _).hasDerivAt $ Icc_mem_nhds_iff.2 ht,
      D.inverseBound⁻¹, inv_pos_of_pos D.inverseBound_pos,
      fun _ _ ↦ (isPositive_adjoint_comp_self _).1,
      fun t x v ↦ norm_sq_lower_of_inverse D.inverseBound_pos (D.inverse_left t _) (D.inverse_norm t x.1) v,
      fun t x v ↦ (congrArg _ $ D.inverse_right ..).trans $ frame_adjoint_inverse D t x.1 v,
      norm A.path, inverseMetricFirstBound D, norm At, fun _ ↦ le_rfl,
      fun t ↦ by grw [norm_coe_le_norm, le_opNorm, fullPathMap_norm, one_mul],
      _, norm_nonneg _, _, norm_coe_le_norm _⟩,
    ρ, g, delta $ expansion k, rho0, fun q hq ↦ { Kc with
      B0 := 2*velocity R H C
      B1 := 12*velocity R H C*(4*R)
      residual := E'
      linear t := Kc.linear ..
      quadratic t := Kc.quadratic ..
      residual_bound t := hE.toFieldTower_weightedNorm_le_two ..
      drift := d/k
      drift_bound t := (geom_two (R := 4*R) (B := 3*|k⁻¹| * velocity R H C+normal R H C/k) ?_ ?_ ?_ ?_ fun n hn ↦ ?_).trans ?_
      .. }, _, delta_pos _, delta_le_one _, hi0, _, _, _, _, hdiv⟩
  repeat' intros; first
    | positivity
    | apply hrho
    | omega
    | grw [hb]; assumption
    | exact (pressureConstant_le _ (fun i hi ↦ coefficient_restrict_level _ hi ▸ base _ _ i $ by omega) _ D.normalLower_pos Kc.B_nonneg).trans $ Kc.pressure_bound _ $ by decide
    | exact (Kc.metric ..).trans_eq $ ite_eq_right $ by omega
    | simp +zetaDelta [exp_sub, exp_log, div_eq_mul_inv, exp_neg, delta, abs_of_pos hk0, inv_le_one₀ hk0, drift] at *; linarith
    | apply base
    | apply hZ.toFieldTower_weightedNorm_le_two
    | apply hZ.toFieldTower_weightedDerivativeNorm_le_twelve
    | rfl
    | have hv κ m u : ‖(velocityMap $ velocityComponents κ m).compLp u‖ ≤ 3 * abs κ * norm u + ‖(normalComponentMap m).compLpL 2 liftMeasure u‖ := by
        rw [show velocityMap _ = κ • velocityMap (velocityComponents 1 0) + velocityMap (velocityComponents 0 m) by
          ext v i
          cases i using Fin.cases
          all_goals simp [velocityComponents], add_compLp, smul_compLp]
        grw [norm_add_le, norm_smul, norm_compLp_le, opNorm_le_bound _ zero_le_one ?_]
        apply add_le_add
        simp
        gcongr
        linarith [abs_nonneg κ]
        refine norm_le_norm_of_ae_le $ (coeFn_compLpL _ u).mp $ (coeFn_compLp _ u).mono fun x h1 h2 ↦ h2 ▸ h1 ▸ ?_
        all_goals simp [norm_eq, Fin.sum_univ_succ, coordinate, scalarEmbed, unitVector, velocityComponents]
      grw [add_mul, mul_assoc, ← toFieldTower_blockNorm_le _ t $ hZ n, ← toFieldTower_blockNorm_le _ t $ hN n]
      simp [mappedBlockNorm, blockNorm, levelNorm_eq_words, mul_sum, ← sum_add_distrib]
      gcongr
      refine le_of_le_of_eq (hv _ _ _) ?_
      congr 2
      simp [correctionDataOfFields, correctionData]
      rw [toJet_word, toJet_word]
      exact (wordDerivative_comp_clm _ (path_evaluation_smooth Z.orbit t) _ _).symm.trans $ congrArg (wordDerivative standardDirection · _ 0) $ funext (map_translation _ · _)
      all_goals grind

end EulerPacketCorrectionCoefficients

def EulerTransversePacketJoin.Budget.correctionCoefficients [CompleteSpace U] {D : Data U} {τ hTau htT B}
    (L : Budget D τ hTau htT B LiftAxis 6) (NB : NormalBudget D 6 L.R) :=
  stageBudget NB L.Rc_nonneg L.C₀_nonneg L.C₁_nonneg L.frame_bound L.frameDerivative_bound
-- Merged_PacketFiveCostPolynomial
namespace EulerPacketFiveCost
open Polynomial EulerBaseTransportL2 EulerPolynomialCost


abbrev inverseRadiusModel {A} [CommSemiring A] (x : A) := 1+8*x+4*x^2+x

def growthEnvelope X :=
  let v := 2*velocity X X X
  let i := X⁻¹
  let q := growthBudgetSlope i X*sobolevEmbeddingConstant 6
  energyConstant (growthBudgetBase i X X+q*v) (q*metricAmplification i)
    (X/i) X X v (12*velocity X X X*(4*X)) X X i

def gradePolynomial n :=
  fixedVelocityGradeCost (X : Polynomial ℝ) X n

def velocityPolynomial := velocity (X : Polynomial ℝ) X X

def growthPolynomial :=
  let μ := 1+C (sqrt 5461)*X
  let s := 1+2*X*(3136*X+1)
  let tr := C (5461*baseTransportConstant)+
    2688*X*(8*X*C (5460*lowerProductConstant 3))
  let p := C $ productConstant 3
  let q := X*X^2*C (sobolevEmbeddingConstant 6)
  let k := X*X
  let v := 2*velocityPolynomial
  1+(X+4*k*k)*k*C (1/2)+q*(v+μ)+
    k*(s+(s*(p*(24*v*X)+X+2*X*p*v)+tr*v)*μ+(s*X*p+tr+(4+32*X)*p)*μ^2)

def fivePolynomial :=
  let I := inverseRadiusModel X
  let g := growthPolynomial*X
  1+(1+163*X)*X^2*(4*X*C (550^2))^110+X+12*g+8*g*(2*(3*velocityPolynomial+X*(gradePolynomial 2+2)))*I+8*g*I


def costConstant  := coefficientCost fivePolynomial
def costPower  := fivePolynomial.natDegree

-- Merged_PacketFiveCostGuards
/-! Uniform, explicit frequency guards for the actual packet correction.
A single polynomial source bound suffices simultaneously for all five
requirements. No eventual threshold is hidden in this statement. -/

end EulerPacketFiveCost
end

section
open EulerTransversePacketPrimary EulerPacketNormalizedPrimary

section
open EulerPeriodicProfile EulerPacketSourcePropagator EulerCylinderSmoothOrbit EulerTransverseSourceFrame
variable [CompleteSpace U]

namespace EulerPacketForwardFactorization
variable (D : Data U) (ξ)
def uncutVelocity t x :=
  physical D ⟨0,le_rfl,D.T_nn⟩ x ξ t

def canonicalVelocity t x :=
  innerCutoff x • uncutVelocity D ξ t x

theorem uncutVelocity_initial  x :
    uncutVelocity D ξ 0 x = D.frame ⟨0,le_rfl,D.T_nn⟩ x ξ := by
  simp [uncutVelocity, physical, Data.clamp, propagator,
    EulerLinearFundamentalExistence.FundamentalPath.forward_backward]

theorem uncutVelocity_equation  t  x :
    HasDerivWithinAt (uncutVelocity D ξ · x)
      (physicalGenerator D x t $ uncutVelocity D ξ t x) (EvolutionInterval D.T) t :=
  physical_hasDerivWithinAt ..
end EulerPacketForwardFactorization

namespace EulerPacketPrimaryFactorization
variable {D : Data U}
  {τ} {hTau : 0 < τ} {hTauT : τ < D.T}
  (B : InitialHistory D hTau hTauT) (ξ)

def uncutVelocity t x :=
  EulerPacketForwardFactorization.uncutVelocity D (B.coefficients.labelCoordinate x ξ ⟨0,le_rfl,hTau.le⟩) t x

theorem uncutVelocity_equation t x :
    HasDerivWithinAt (uncutVelocity B ξ · x)
      (physicalGenerator D x t $ uncutVelocity B ξ t x) (EvolutionInterval D.T) t :=
  physical_hasDerivWithinAt ..

def canonicalVelocity t x :=
  EulerPacketForwardFactorization.canonicalVelocity D
    (B.coefficients.labelCoordinate x ξ ⟨0,le_rfl,hTau.le⟩) t x

theorem physical_homogeneous_unique {T} {G : IccPath T EndSpace} {f : ℝ → Space} (g : ℝ → Space)
    (hf : ∀ t, HasDerivWithinAt f (G t $ f t) (EvolutionInterval T) t)
    (s t : EvolutionInterval T) (h0 : f s = g s)
    (hg : ∀ t, HasDerivWithinAt g (G t $ g t) (EvolutionInterval T) t := by simp [hasDerivWithinAt_const]) : f t = g t := by
  let U := constructedEvolution T (le_trans s.2.1 s.2.2) G
  rcases deriv_zero_const T $ Subtype.forall.1 fun r ↦
    ((U.backward_derivative r).clm_apply $ (hf r).sub $ hg r).congr_deriv $ by simp [extendPath] with h
  simpa [extendPath, h0, ← comp_apply, U.forward_backward, sub_eq_zero] using
    congrArg (U.forward t) $ (h t).trans (h s).symm


open Wave Data SmoothCoefficientPath Submodule EulerElapsedTimePathGluing EulerCylinderConstantMap EulerTransverseEndpointCoordinates EulerTimeContinuousPrimitive EulerCylinderRetractRepresentative EulerFixedEndpointClassical in
theorem vector_factorization_scaled {δ} (hdelta : 0 < δ) hs a (t : EvolutionInterval D.T) x θ :
    (primaryWave hTauT B $ initialData D hdelta (a • ξ) hs).vector (t,x,θ) =
      (a*profile δ θ) • canonicalVelocity B ξ t x := by
  let Y := initialData D hdelta (a • ξ) hs
  let W := primaryWave hTauT B Y
  refine physical_homogeneous_unique (G := physicalGenerator D x) _
    (fun s ↦ (Field.raw_hasDerivWithinAt W.vectorField_time ..).congr_deriv ?_)
    (D.clamp 0) t ?_ fun s ↦
      (((uncutVelocity_equation ..).const_smul $ innerCutoff x).const_smul $ a*profile δ θ).congr_deriv $ by simp
  rcases W.jet_equation s x θ with h
  dsimp [linearPart] at h
  rw [Field.slicedJet_temporal _ D.T_pos _ W.vectorField_time, fastPressure_pressureJet $ W.scalar_smooth .., (scalar_hasDerivAt ..).deriv] at h
  simp_all [vector, strain, normalField, slicedJet, normalResidual, physicalGenerator_apply]
  linear_combination (norm := module) h
  simp [vector, clamp]
  let C := B.coefficients
  let J := referenceEmbedding _ D.R
  let L := J.adjoint
  have hL v : L (J v) = v := by simp [L, J, referenceEmbedding, adjoint_subtypeL]
  rcases C.time_pos.le with hT
  have hv := C.endpointCoordinate_orbit_contDiff ?_ ?_ ?_ _ Y.2
  have ha := C.endpointAcceleration_orbit_contDiff ?_ ?_ ?_ _ Y.2
  have hd : CylinderOrbitSmooth $ integral _ hT $ C.endpointCoordinate Y.1 := by
    convert ← (EulerContinuousTimeIntegral.integral _ hT).contDiff.comp hv using 1
    ext : 2
    exact (translate _).intervalIntegral_comp_comm $ extendPath hT $ C.endpointCoordinate _
  rcases pointField_ae J L _ hv hL with hVae
  have := pointField_continuous (K := EvolutionInterval τ) J L
  let pPath q hq : IccPath τ U :=
    ⟨(pointField J L q hq · (x, θ)), by unfold EulerCylinderRetractRepresentative.pointField EulerCylinderSmoothOrbit.pointField; fun_prop⟩
  have hpp {p q : CylinderTimePath τ U} hp hq (h : IccPath.HasDerivative hT p q) :
      IccPath.HasDerivative hT (pPath p hp) (pPath q hq) :=
    (L.hasFDerivAt.comp_hasDerivWithinAt _ $ pointField_hasDerivWithinAt (p := pathMap J p) (f := pathMap J q) _ _
      ((map J).hasFDerivAt.comp_hasDerivWithinAt _ $ h ·) · (x, θ))
  erw [pf_eq (pointField_continuous W.past_orbit ⟨0, le_rfl, hT⟩) $ join_left (u := W.past) ⟨0, le_rfl, hT⟩ ▸ EulerCylinderSmoothOrbit.pointField_ae .., ((congrFun (pf_eq (by fun_prop)
      $ (fullOperatorMap_ae _ _).trans $ (hVae _).mono fun _ ↦ congrArg _) _).trans $
    congrArg _ $ ContinuousMap.congr_fun (unique C.time_pos
    (C.labelFrame_second_derivative _) (C.labelFrame_equation _) _
    (hpp hd hv $ integral_hasDerivWithinAt _ hT _)
    (hpp hv ha $ C.endpointCoordinate_hasDerivWithinAt _)
    (congrFun (pointField_eq J L _ hd hL _ _ continuous_const $ by rw [integral_initial]; exact Lp.coeFn_zero ..) _)
    (congrFun (pointField_eq J L _ hd hL _ _ (smoothField_continuous _ $ field_smooth δ hdelta $ a • ξ) $ (show Y.1.1 = integral _ hT _ _ by
      rcases forced_reconstruction C.lower_pos C.frame_lower C.frame_derivative
        C.potential_nonneg C.hessian_upper C.small C.time_pos (fullPath_hasDerivWithinAt _ _ _ C.secondCoefficient C.second_derivative) C.frame_equation Y.1 with he
      rw [← initialPrimitive_pathLp, Lp.ext $ (pathLp_ae _ _ $ C.endpointCoordinate _).trans (he.2.1 ▸ he.1).symm]
      symm
      apply displacement_terminal
      exact C.time_pos) ▸ terminal_ae ..) _)
    fun s ↦
      congrFun (Measure.eq_of_ae_eq (by
        filter_upwards [C.endpoint_coordinate_equation_ae Y.1 s, hVae s, pointField_ae J L _ ha hL s] with y hy hV hA
        simpa only [hA, hV] using hy)
        (by fun_prop [gram]) $ by fun_prop) _) _ : _ = C.labelVelocity _ _ _)]
  simp [uncutVelocity, EulerPacketForwardFactorization.uncutVelocity_initial, smul_smul, mul_left_comm, mul_comm]
  rfl
  any_goals apply translation_contDiff

end EulerPacketPrimaryFactorization
end

def EulerTransverseGeneratorDifference.generatorDifferenceCost (c q r deltaQ deltar : ℝ) :=
  (4*(c⁻¹)^2*q^2*r + 2*c⁻¹*r)*deltaQ + 2*c⁻¹*q*deltar

namespace EulerTransverseHistoryBounds
open ContinuousMap EulerTimeH1FrameTransport EulerTransverseInitialInverse EulerTransverseEndpointBounds EulerTransverseEndpointDifference EulerTransverseEndpointCoordinates EulerTransverseGeneratorDifference EulerTransverseForwardInverse EulerTimeH1GeneratorBounds EulerCoerciveEndpointBounds EulerCoerciveProjection EulerTimeH1Reconstruction EulerTransverseFixedEndpoint EulerTransverseEndpointParameter EulerInitialTimePrimitive EulerTimeLpCoefficientGevrey EulerTimeH1OperatorProduct EulerContinuousPathCalculus

def slopeCost T d a r := r * (1+d^2*(2*r^2)*a) * (affineCost T*d)

def slopeDifferenceCost T d a r δd δa :=
  r * (affineCost T * endpointDifferenceCost d (2*r^2) a δd δa + δd * slopeCost T d a r)

def historyCost T c q q1 d a r :=
  q * traceCost T (2*c⁻¹*q*q1) * slopeCost T d a r

def historyDifferenceCost T c q q1 d a r deltaQ deltaQ1 δH :=
  deltaQ * traceCost T (2*c⁻¹*q*q1) * slopeCost T d a r +
    q * (2*(1+T)*generatorDifferenceCost c q q1 deltaQ deltaQ1*slopeCost T d a r +
      traceCost T (2*c⁻¹*q*q1)*slopeDifferenceCost T d a r (T*deltaQ1+deltaQ) (T^2*δH))

theorem historyDifferenceCost_le_scale {T c q q1 d a r x y z} L0 L1 LH {s}
    (hT : 0 ≤ T) (hc : 0 ≤ c) (hq : 0 ≤ q) (hq1 : 0 ≤ q1)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hx : x ≤ L0*s) (hy : y ≤ L1*s) (hz : z ≤ LH*s) :
    historyDifferenceCost T c q q1 d a r x y z ≤
      historyDifferenceCost T c q q1 d a r L0 L1 LH * s := by
  unfold historyDifferenceCost slopeDifferenceCost slopeCost endpointDifferenceCost generatorDifferenceCost traceCost affineCost
  grw [hx, hy, hz]
  linarith

variable [CompleteSpace U]

variable (T) (hT : 0 ≤ T)
  (Q Q1 : IccPath T $ CLM U E)
  (H : IccPath T $ CLEnd E)
  (c) (hc : 0 < c) (hQ : ∀ t v, c * norm v ^ 2 ≤ ‖Q t v‖ ^ 2)
  (hd : ∀ t,
    HasDerivWithinAt (extendPath hT Q) (Q1 t) (EvolutionInterval T) t)
  (K) (hK : 0 ≤ K) (hH : ∀ t v, ⟪H t v, v⟫ ≤ K * norm v ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

variable {T Q Q1 H c K} in
theorem coordinateSlope_norm_le {d a r}
    (hD : T * norm Q1 + norm Q ≤ d) (hA : 1 + T ^ 2 * norm H ≤ a)
    (hr : transportCost Q Q1 c ≤ r) :
    ‖coordinateSlope hc hQ hd hK hH hsmall‖ ≤ slopeCost T d a r ∧ 0 ≤ d ∧ 0 ≤ a ∧ 0 ≤ r := by
  have := le_trans (by positivity) hD
  have := le_trans (by positivity) hA
  have := le_trans (by
    unfold transportCost
    positivity) hr
  unfold slopeCost affineCost
  and_intros
  rw [opNorm_le_iff]
  intro
  grw [norm_le_initialProductDerivative T hT Q _ c hc hQ hd, coordinateSlope_product, hr, le_opNorm, fixedEndpointDerivative, fixedEndpointCorrection, EulerTransverseEndpointEnergy.energyOperator, norm_sub_le]
  repeat grw [opNorm_comp_le]
  grw [adjoint.norm_map, coerciveInverse_norm_le, inv_fixedCoercivity_le (hr := hr), dirichlet_norm_le, hA, affineTrial_norm_le, affineCost, fixedFrameDerivative_norm_le, fixedFrameDerivative_norm_le, hD, hD, hD]
  linarith
  apply initialPrimitive_norm_le_time
  all_goals positivity

variable {T Q Q1 c} in
theorem generator_norm_le {q r} (hQn : norm Q ≤ q) (hQ1n : norm Q1 ≤ r) :
    ‖generator T Q Q1 c hc hQ‖ ≤ 2 * c⁻¹ * q * r := by
  have := le_trans (norm_nonneg Q) hQn
  grw [← hQ1n]
  rw [norm_le]
  intro t
  unfold generator gramInversePath
  simp [norm_smul]
  grw [opNorm_comp_le, opNorm_comp_le, gramInverse_norm, LinearIsometryEquiv.norm_map, norm_coe_le_norm, norm_coe_le_norm, hQn]
  linarith
  positivity

variable (P P1 : IccPath T $ CLM U E)
  (G : IccPath T $ CLEnd E)
  (hP : ∀ t v, c * norm v ^ 2 ≤ ‖P t v‖ ^ 2)
  (hp : ∀ t,
    HasDerivWithinAt (extendPath hT P) (P1 t) (EvolutionInterval T) t)
  (hG : ∀ t v, ⟪G t v, v⟫ ≤ K * norm v ^ 2)
  (hTpos : 0 < T) (q q1 d a r) (hQn : norm Q ≤ q)
include hTpos hQn
attribute [local simp] timeMultiplier add_sub_add_comm initialProductDerivative affineTrial smul_sub in
theorem historyVelocity_sub_norm_le_of_coefficient_bounds (hPn : norm P ≤ q) (hQ1n : norm Q1 ≤ q1) (hP1n : norm P1 ≤ q1)
    (hD : T * norm Q1 + norm Q ≤ d) (hD' : T * norm P1 + norm P ≤ d)
    (hA : 1 + T ^ 2 * norm H ≤ a) (hA' : 1 + T ^ 2 * norm G ≤ a)
    (hr : transportCost Q Q1 c ≤ r) (hr' : transportCost P P1 c ≤ r)
    L0 L1 LH s (h0 : ‖Q-P‖ ≤ L0*s) (h1 : ‖Q1-P1‖ ≤ L1*s) (hHdiff : ‖H-G‖ ≤ LH*s) :
    ‖historyVelocity hc hQ hd hK hH hsmall -
      historyVelocity hc hP hp hK hG hsmall‖ ≤
      historyDifferenceCost T c q q1 d a r L0 L1 LH * s := by
  have := le_trans (norm_nonneg Q) hQn
  have := le_trans (norm_nonneg Q1) hQ1n
  rcases coordinateSlope_norm_le hT hc hQ hd hK hH hsmall hD hA hr with ⟨hS, hd0, ha0, hr0⟩
  apply (historyDifferenceCost_le_scale (hx := h0) (hy := h1) (hz := hHdiff) ..).trans'
  unfold historyDifferenceCost generatorDifferenceCost slopeDifferenceCost endpointDifferenceCost
  rw [mul_assoc]
  refine (comp_sub_bound ((multiplier_norm P).trans hPn) (comp_bound (generatorTrace_norm_le T hT hTpos _ _ $ generator_norm_le hc hQ hQn hQ1n) hS) ?_ $ comp_sub_bound (generatorTrace_norm_le T hT hTpos _ _ $ generator_norm_le hc hP hPn hP1n) hS ?_ ?_ :)
  exact multiplier_norm $ Q-P
  unfold generatorTrace
  grw [add_sub_add_left_eq_sub, ← comp_sub, opNorm_comp_le, derivativePart_norm_le T hTpos, multiplier_sub_norm_le, sqrt_le_one_add T hT]
  gcongr
  rw [norm_le]
  intro t
  simp only [generator, gramInversePath, gramInverse, ContinuousMap.coe_mk, ContinuousMap.sub_apply, gram]
  grw [← smul_sub, norm_smul, norm_neg, norm_two, comp_sub_bound le_rfl le_rfl le_rfl le_rfl, coerciveInverse_norm_le, coerciveInverse_norm_sub_le, norm_sub_rev, comp_sub_bound le_rfl le_rfl le_rfl le_rfl, opNorm_comp_le, comp_sub_bound le_rfl le_rfl le_rfl le_rfl, ← map_sub]
  simp only [LinearIsometryEquiv.norm_map, ← ContinuousMap.sub_apply]
  repeat grw [norm_coe_le_norm]
  grw [hQn, hQn, hPn, hQ1n]
  linarith
  positivity
  set δ := T * ‖Q1-P1‖ + ‖Q-P‖
  rcases (fixedFrameDerivative_norm_le T hT Q Q1).trans hD with hx
  rcases (fixedFrameDerivative_norm_le T hT P P1).trans hD' with hd'
  rcases (adjoint.norm_map _).trans_le hd' with hy'
  rcases (dirichlet_norm_le T hT (initialPrimitive_norm_le_time T hT) H).trans hA with ha
  rcases comp_bound ((adjoint.norm_map _).trans_le hx) ha with hya
  rcases (dirichlet_norm_le T hT (primitive_norm_le_time T hT) H).trans hA with hb
  rcases inv_fixedCoercivity_le T hT Q Q1 c hc hr with hR
  rcases inv_fixedCoercivity_le T hT P P1 c hc hr' with hR'
  have hdd : ‖fixedFrameDerivative hT Q Q1 - fixedFrameDerivative hT P P1‖ ≤ δ := by
    simpa [fixedFrameDerivative, productDerivative] using fixedFrameDerivative_norm_le T hT (Q-P) $ Q1-P1
  rcases (adjoint.norm_map _).trans_le hdd with hD2
  rcases affineTrial_norm_le T hT (Q-P) $ Q1-P1 with hat
  rw [adjoint.map_sub] at hD2
  rw [opNorm_le_iff]
  intro ξ
  grw [_root_.sub_apply, show ∀ u v, ‖u-v‖ ≤ r * (δ * norm u + ‖initialProductDerivative hT Q Q1 u - initialProductDerivative hT P P1 v‖) from fun u v ↦ by
    grw [norm_le_initialProductDerivative T hT P _ c hc hP hp, hr', map_sub, norm_sub_le_norm_sub_add_norm_sub _ $ initialProductDerivative hT Q Q1 u, norm_sub_rev, ← _root_.sub_apply, le_opNorm]
    gcongr
    simpa using product_norm_le T hT _ (initialPrimitive_norm_le_time T hT) (Q-P) $ Q1-P1, coordinateSlope_product, coordinateSlope_product, ← _root_.sub_apply, fixedEndpointDerivative, fixedEndpointDerivative, sub_sub_sub_comm, le_of_opNorm_le _ hS ξ]
  refine (mul_le_mul_of_nonneg_left (add_le_add_right (le_of_opNorm_le _ (norm_sub_le_of_le (by simpa using hat) $ comp_sub_bound (comp_bound hd' $ comp_bound ((coerciveInverse_norm_le ..).trans hR') $ comp_bound hy' $ (dirichlet_norm_le T hT (initialPrimitive_norm_le_time T hT) G).trans hA') ((affineTrial_norm_le ..).trans $ mul_le_mul_of_nonneg_left hD ?_) (comp_sub_bound hd' (comp_bound ((coerciveInverse_norm_le ..).trans hR) hya) hdd $ comp_sub_bound ((coerciveInverse_norm_le ..).trans hR') hya ((coerciveInverse_norm_sub_le ..).trans $ mul_le_mul (mul_le_mul hR hR' ?_ ?_) ((norm_sub_rev _ _).trans_le $ comp_sub_bound hy' (comp_bound hb hx) hD2 $ by simpa using norm_add_le_of_le (comp_bound hb hdd) $ comp_bound (dirichlet_sub_norm_le T hT (primitive_norm_le_time T hT) H G) hd') ?_ ?_) $ comp_sub_bound hy' ha hD2 $ dirichlet_sub_norm_le T hT (initialPrimitive_norm_le_time T hT) H G) $ by simpa using hat) ξ) _) hr0).trans_eq $ by ring
  all_goals
    try delta affineCost fixedCoercivity slopeCost
    positivity

end EulerTransverseHistoryBounds

namespace EulerPacketMovingFrame
open Fin EulerPacketRay
def velocityScale (ε : ℝ) (i : Fin 3)  := if i = 1 then 1 else ε

theorem thirdVelocity_of_pairing {R V : Fin 3 → ℝ} (hN : R 2 ≠ 0)
    (hRV : R 0*V 0+R 1*V 1+R 2*V 2 = 0) :
    V 2 = velocityThird (R 0) (R 1) (R 2) (V 0) (V 1) := eq_div_of_mul_eq hN $ by linarith

variable (B M : EndSpace) (p q : Space)
theorem inner_cross_first : inner ℝ p (cross p q) = 0 := by simp [← dot_eq_inner, cross]

theorem inner_cross_second : inner ℝ q (cross p q) = 0 := by simp [← dot_eq_inner, cross]

theorem inner_cross_cross r s :
    ⟪cross p q,cross r s⟫ = inner ℝ p r*inner ℝ q s - inner ℝ p s*inner ℝ q r := by
  simp [← dot_eq_inner, cross, cross_dot_cross]

def frame : Fin 3 → Space := ![p, q, cross p q]

def frameRate  :=
  ![rayRate B p, velocityRate B p q,
    cross (rayRate B p) q + cross p (velocityRate B p q)]

def frameMatrix i j :=
  ⟪frame p q i, B (frame p q j)⟫

section
variable (c) (m v r w : ℝ → Space) (t i)

def normalizedFrame := frame (unit $ m t) $ unit $ v t

def primaryShear := c*(‖m t‖*‖v t‖)
def movingRay :=
  ⟪normalizedFrame m v t i,r t⟫

def movingVelocity :=
  ⟪normalizedFrame m v t i,w t⟫

end

abbrev TransverseODE (m v : ℝ → Space) S t :=
  HasDerivWithinAt v (-B (v t)+(2*⟪m t,B $ v t⟫/‖m t‖^2) • m t) S t

attribute [local simp] funext_iff unit real_inner_smul_left real_inner_smul_right real_inner_comm rayRate velocityRate adjoint_inner_right inner_add_right normalizedFrame frame frameRate in
theorem normalizedFrame_hasDerivWithinAt {B m v t S}
    (hm : HasDerivWithinAt m (-B.adjoint (m t)) S t)
    (hv : TransverseODE B m v S t)
    (hm0 : m t ≠ 0) (hv0 : v t ≠ 0) (hmv : ⟪m t,v t⟫ = 0) i :
    HasDerivWithinAt (normalizedFrame m v · i)
      (frameRate B (unit $ m t) (unit $ v t) i) S t := by
  fin_cases i
  rotate_right
  apply crossOperator.flip.hasDerivWithinAt_of_bilinear
  any_goals
    convert! ((hm.norm_sq.sqrt _).inv _).smul hm using 1
    all_goals simp_all
    module
  all_goals
    convert! ((hv.norm_sq.sqrt _).inv _).smul hv using 1
    all_goals simp_all
    module

section
variable (B M E : EndSpace) {h p q r w} (x) (hp : inner ℝ p p = 1) (hq : inner ℝ q q = 1) (hpq : inner ℝ p q = 0)
include hp hq hpq
section
attribute [local simp] forall_fin_succ frame real_inner_comm inner_cross_first inner_cross_second
theorem frame_orthonormal : Orthonormal ℝ $ frame p q := by
  simp_all [orthonormal_iff_ite, inner_cross_cross, -inner_self_eq_norm_sq_to_K]

theorem frameMatrix_parent :
    frameMatrix (B + h • rankOne ℝ q p + E) p q =
      parentEntry (frameMatrix B p q) (frameMatrix E p q) h := by
  unfold frameMatrix parentEntry
  simp_all [funext_iff, inner_add_right, real_inner_smul_right, -inner_self_eq_norm_sq_to_K]
  ring
end

def frameBasis :=
  let h := frame_orthonormal hp hq hpq
  OrthonormalBasis.mk h $ (h.linearIndependent.span_eq_top_of_card_eq_finrank $ by simp).ge

theorem frameBasis_apply i : frameBasis hp hq hpq i = frame p q i := by
  unfold frameBasis
  simp

theorem frameMatrix_abs_le i j : |frameMatrix B p q i j| ≤ norm B := by
  grw [frameMatrix, abs_real_inner_le_norm, le_opNorm]
  simp_all [(frame_orthonormal ..).norm_eq_one]

theorem frame_inner_expand y : ∑ j, ⟪frame p q j,x⟫ * ⟪frame p q j,y⟫ = inner ℝ x y := by
  simpa [frameBasis_apply, real_inner_comm] using (frameBasis hp hq hpq).sum_inner_mul_inner x y

theorem frame_norm_sq :
    ∑ j, ⟪frame p q j,x⟫^2 = norm x^2 := by
  simp_all [pow_two, frame_inner_expand]

theorem frame_flux :
    ∑ i, ⟪frame p q i,r⟫ * (∑ j, frameMatrix M p q i j * ⟪frame p q j,w⟫) = ⟪r,M w⟫ := by
  simp_rw [frameMatrix, ← adjoint_inner_left, real_inner_comm $ frame p q _]
  simp_all [frame_inner_expand, adjoint_inner_left]

end


section
section
variable (m v r w : ℝ → Space) (s0 t0 a ε τ : ℝ) (i)

def physicalTime := t0 + (ε/a)*τ

def scaledRay :=
  movingRay m v r (physicalTime t0 a ε τ) i / (s0*rayScale ε i)

def scaledVelocity :=
  movingVelocity m v w (physicalTime t0 a ε τ) i / velocityScale ε i

end

theorem scaledVelocity_restore m v w {t0 a ε τ}
    (he' : ε ≠ 0) i :
    velocityScale ε i*scaledVelocity m v w t0 a ε τ i = movingVelocity m v w (physicalTime t0 a ε τ) i :=
  by grind [scaledVelocity, velocityScale]

section
variable (m v : ℝ → Space) (a ε t)

def scaledAction :=
  scaledVelocityEntry a ε $ frameMatrix M (unit $ m t) $ unit $ v t

def scaledTransport :=
  scaledVelocityEntry a ε fun i j ↦ frameMatrix M (unit $ m t) (unit $ v t) i j +
    frameSkew (frameMatrix B (unit $ m t) $ unit $ v t) i j

end

attribute [local simp] sum_univ_three normalizedFrame movingRay scaledRay rayScale velocityScale inner_add_right real_inner_smul_right adjoint_inner_right rayRate velocityRate frameSkew inner_cross_first inner_cross_second inner_cross_cross
theorem scaled_pairing_zero {m v r w s0 t0 a ε τ}
    (hs0 : s0 ≠ 0) (he' : ε ≠ 0)
    (hm : m (physicalTime t0 a ε τ) ≠ 0) (hv : v (physicalTime t0 a ε τ) ≠ 0)
    (hmv : ⟪m $ physicalTime t0 a ε τ,v $ physicalTime t0 a ε τ⟫ = 0)
    (hrw : ⟪r $ physicalTime t0 a ε τ,w $ physicalTime t0 a ε τ⟫ = 0) :
    scaledRay m v r s0 t0 a ε τ 0*scaledVelocity m v w t0 a ε τ 0 +
      scaledRay m v r s0 t0 a ε τ 1*scaledVelocity m v w t0 a ε τ 1 +
      scaledRay m v r s0 t0 a ε τ 2*scaledVelocity m v w t0 a ε τ 2 = 0 := by
  have := frame_inner_expand _ (unit_inner_self hm) (unit_inner_self hv) (unit_inner_zero hmv) _ ▸ hrw
  simp_all [scaledVelocity, movingVelocity]
  grind

variable {m v r w s0 t0 a ε τ S} {U : Set ℝ}
    (ha : a ≠ 0) (he' : ε ≠ 0) (hs0 : s0 ≠ 0)
    (hmap : MapsTo (physicalTime t0 a ε) U S)
    (hm : HasDerivWithinAt m (-adjoint B (m $ physicalTime t0 a ε τ)) S $ physicalTime t0 a ε τ)
    (hv : TransverseODE B m v S $ physicalTime t0 a ε τ)
    (hr : HasDerivWithinAt r (-adjoint M (r $ physicalTime t0 a ε τ)) S $ physicalTime t0 a ε τ)
    (hw : TransverseODE M r w S $ physicalTime t0 a ε τ)
    (hm0 : m (physicalTime t0 a ε τ) ≠ 0) (hv0 : v (physicalTime t0 a ε τ) ≠ 0)
    (hmv : ⟪m $ physicalTime t0 a ε τ,v $ physicalTime t0 a ε τ⟫ = 0)
    (hrw : ⟪r $ physicalTime t0 a ε τ,w $ physicalTime t0 a ε τ⟫ = 0)
    (hN : scaledRay m v r s0 t0 a ε τ 2 ≠ 0)
include hmap hm hv hm0 hv0 hmv











theorem scaledInner_hasDerivWithinAt {x L y}
    (hx : HasDerivWithinAt x (-L (x $ physicalTime t0 a ε τ)+y) S $ physicalTime t0 a ε τ)
    i c :
    let t := physicalTime t0 a ε τ
    let p := unit $ m t
    let q := unit $ v t
    HasDerivWithinAt (fun s ↦ movingVelocity m v x (physicalTime t0 a ε s) i/c)
      ((-∑ j, (frameMatrix L p q i j-frameSkew (frameMatrix B p q) j i)*movingVelocity m v x t j
        +⟪frame p q i,y⟫)*(ε/a)/c) U τ := by
  refine ((((normalizedFrame_hasDerivWithinAt hm hv hm0 hv0 hmv i).inner ℝ hx).congr_deriv ?_).comp τ
    ((hasDerivAt_const_mul _).const_add _).hasDerivWithinAt hmap).div_const c
  rcases (frame_inner_expand · (unit_inner_self hm0) (unit_inner_self hv0) $ unit_inner_zero hmv) with F
  have hx p q z : ⟪p,cross z q⟫ = ⟪q,cross p z⟫ ∧ ⟪q,cross p z⟫ = -⟪cross p q,z⟫ := by
    simp [← dot_eq_inner, cross, cross_apply, dotProduct]
    grind
  simp [movingVelocity, ← adjoint_inner_left, ← F $ adjoint L _, ← F $ frameRate ..]
  fin_cases i
  all_goals simp [frame, frameRate, frameMatrix, real_inner_comm,
    inner_eq_zero_symm.1 $ inner_cross_first .., inner_eq_zero_symm.1 $ inner_cross_second ..,
    unit_norm hm0, unit_norm hv0, unit_inner_zero hmv, hx (unit $ m _) $ unit $ v _]
  all_goals ring

include ha he' hs0

include hr in
theorem scaledRay_hasDerivWithinAt i :
    let t := physicalTime t0 a ε τ
    let p := unit $ m t
    let q := unit $ v t
    HasDerivWithinAt (scaledRay m v r s0 t0 a ε · i)
      (∑ j, scaledRayEntry a ε (frameMatrix M p q) (frameSkew $ frameMatrix B p q)
        i j * scaledRay m v r s0 t0 a ε τ j) U τ := by
  apply (scaledInner_hasDerivWithinAt B hmap hm hv hm0 hv0 hmv (y := 0) (by simpa) ..).congr_deriv
  fin_cases i
  all_goals simp [movingVelocity, scaledRayEntry, frameMatrix, real_inner_comm]
            field

include hw hrw hN in
theorem scaledVelocity_firstTwo_hasDerivWithinAt :
    let R := scaledRay m v r s0 t0 a ε τ
    let V := scaledVelocity m v w t0 a ε τ
    let A := scaledAction M m v a ε $ physicalTime t0 a ε τ
    let C := scaledTransport B M m v a ε $ physicalTime t0 a ε τ
    HasDerivWithinAt (scaledVelocity m v w t0 a ε · 0)
      (velocityFirstRhs A C ε (R 0) (R 1) (R 2) (V 0) $ V 1) U τ ∧
    HasDerivWithinAt (scaledVelocity m v w t0 a ε · 1)
      (velocitySecondRhs A C ε (R 0) (R 1) (R 2) (V 0) $ V 1) U τ := by
  constructor
  all_goals
    apply (scaledInner_hasDerivWithinAt B hmap hm hv hm0 hv0 hmv hw ..).congr_deriv
    simp [velocityFirstRhs, velocitySecondRhs,
      scaledTransport, scaledVelocityEntry, unit_norm hm0, unit_norm hv0, unit_inner_zero hmv,
      thirdVelocity_of_pairing hN $ scaled_pairing_zero hs0 he' hm0 hv0 hmv hrw,
      ← show ∑ i, _ * ∑ j, _ * movingVelocity m v w _ j = _ from frame_flux M ..,
      ← frame_norm_sq _ (unit_inner_self hm0) (unit_inner_self hv0) _,
      velocityNumerator, rayDenominator, scaledAction, ← scaledVelocity_restore m v w he']
    field
end
theorem scaled_inner_difference_le {p x y : Space} {b c D}
    (hp : norm p = 1) (hc : 0 < c) (hcb : c ≤ b) (hxy : ‖x-y‖ ≤ D) :
    |inner ℝ p x/b-inner ℝ p y/b| ≤ D/c := by
  grw [div_sub_div_same, ← inner_sub_right, abs_div, abs_real_inner_le_norm, hp, abs_of_pos $ by linarith, one_mul, ← hcb, hxy]
open HasDerivWithinAt
def rescaledFrame (B : ℝ → EndSpace) (m v : ℝ → Space) t0 a ε τ :=
  frameMatrix (B $ physicalTime t0 a ε τ)
    (unit $ m $ physicalTime t0 a ε τ) $ unit $ v $ physicalTime t0 a ε τ

def rescaledShear c m v t0 a ε τ :=
  primaryShear c m v $ physicalTime t0 a ε τ

variable {B B1 M E : ℝ → EndSpace} {m v c t0 a ε Θ G d β S}
    (ha : 1/2 ≤ a) (he' : 0 < ε) (hQ' : 1 ≤ Θ) (hG : 1 ≤ G) (hd : 0 ≤ d)
    (hsmall : 16*(ε*Θ*(4*G)^2+d) ≤ 1)
    (hmap : MapsTo (physicalTime t0 a ε) (EvolutionInterval Θ) S)
    (hBd : ∀ t ∈ S, HasDerivWithinAt B (B1 t) S t)
    (hmd : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t)
    (hvd : ∀ t ∈ S, TransverseODE (B t) m v S t)
    (hm0 : ∀ t ∈ S, m t ≠ 0) (hv0 : ∀ t ∈ S, v t ≠ 0)
    (hmv : ∀ t ∈ S, ⟪m t,v t⟫ = 0)
    (hB : ∀ t ∈ S, ‖B t‖ ≤ G) (hB1 : ∀ t ∈ S, ‖B1 t‖ ≤ G^2)
    (hE : ∀ t ∈ S, ‖E t‖ ≤ d)
    (hparent : ∀ t ∈ S, M t = B t+
      primaryShear c m v t • rankOne ℝ (unit $ v t) (unit $ m t)+E t)
    (hb0 : rescaledFrame B m v t0 a ε 0 0 1 = a)
    (hk0 : rescaledFrame B m v t0 a ε 0 2 1 = a*β)
    (hh0 : rescaledShear c m v t0 a ε 0 = a/ε^2)
include ha he' hQ' hG hd hsmall hmap hBd hmd hvd hm0 hv0 hmv hB hB1 hE hb0 hk0 hh0
theorem physical_motion_errors :
    let e := 16*(ε*Θ*(4*G)^2+d)
    let F := rescaledFrame B m v t0 a ε
    let f := (ε ^ 2 * rescaledShear c m v t0 a ε · / a)
    ε ≤ e ∧ ∀ τ ∈ EvolutionInterval Θ,
      |f τ - 1| ≤ e ∧
      (∀ i j, |ε * F τ i j / a| ≤ e) ∧
      (∀ i j, |rescaledFrame E m v t0 a ε τ i j / a| ≤ e) ∧
      |F τ 0 1 / a - 1| ≤ e ∧ |F τ 2 1 / a - β| ≤ e := by
  intro e Bf f
  rcases lt_of_lt_of_le one_half_pos ha with h0
  have key {x y} (hx : abs x ≤ y / 2) : |x / a| ≤ y := by
    grw [abs_div, abs_of_pos h0, ← ha]
    linarith
  have hs : ‖ε/a‖ ≤ 2*ε := key $ by linarith [abs_of_pos he']
  have O t ht X := frameMatrix_abs_le X (unit_inner_self $ hm0 t ht) (unit_inner_self $ hv0 t ht) $ unit_inner_zero $ hmv t ht
  have hBF τ hz i j : |Bf τ i j| ≤ G := le_trans (O _ (hmap hz) ..) $ hB _ $ hmap hz
  have U t ht := (frame_orthonormal (unit_inner_self $ hm0 t ht) (unit_inner_self $ hv0 t ht) $ unit_inner_zero $ hmv t ht).norm_eq_one
  have R t (ht : t ∈ S) k : ‖frameRate (B t) (unit $ m t) (unit $ v t) k‖ ≤ 6*G := by
    specialize hB t ht
    fin_cases k
    all_goals
      simp [frameRate, rayRate, velocityRate]
      repeat grw [norm_add_le, cross_norm_le]
      repeat grw [norm_add_le]
      simp only [norm_neg, norm_smul, norm_mul]
      repeat grw [norm_inner_le_norm]
      repeat grw [le_opNorm]
      simp [unit_norm, *]
      linarith
  have K i j τ hz := le_trans (norm_image_sub_le_of_norm_deriv_le_segment' (fun τ hz ↦
      have ht := hmap hz
      have N := normalizedFrame_hasDerivWithinAt (hmd _ ht) (hvd _ ht) (hm0 _ ht) (hv0 _ ht) $ hmv _ ht
      ((N i).inner ℝ $ (hBd _ ht).clm_apply $ N j).comp τ ((hasDerivAt_const_mul _).const_add _).hasDerivWithinAt hmap) (fun τ hz ↦
      have ht := hmap $ Ico_subset_Icc_self hz
      by grw [normalizedFrame, norm_mul, norm_add_le, norm_inner_le_norm, norm_inner_le_norm, norm_add_le, le_opNorm, le_opNorm, le_opNorm, U _ ht, U _ ht, R _ ht, R _ ht, hB1 _ ht, hB _ ht, hs]) τ hz) $ mul_le_mul_of_nonneg_left (by simpa using hz.2) $ by positivity
  have hHd τ (hz : τ ∈ EvolutionInterval Θ) : HasDerivWithinAt f (-(Bf τ 0 0+Bf τ 1 1)*f τ*(ε/a)) (EvolutionInterval Θ) τ := by
    rcases hmap hz with ht
    specialize hm0 _ ht
    specialize hv0 _ ht
    convert! ((((((hmd _ ht).norm_sq.sqrt $ by simpa).mul $ (hvd _ ht).norm_sq.sqrt $ by simpa).const_mul c).comp τ
        ((hasDerivAt_const_mul _).const_add _).hasDerivWithinAt hmap).const_mul $ ε ^ 2).div_const a using 1
    all_goals simp +zetaDelta [rescaledFrame, rescaledShear, primaryShear, frameMatrix, frame, unit, inner_add_right, adjoint_inner_right, real_inner_smul_left, real_inner_smul_right, real_inner_comm, *]
    field
  choose c' hc hm using isCompact_Icc.exists_isMaxOn (by
    simp
    linarith) (continuousOn hHd).abs
  have hd x hx := le_trans (norm_image_sub_le_of_norm_deriv_le_segment' hHd (fun t ht ↦
      have ht := Ico_subset_Icc_self ht
      by grw [norm_mul, hs, norm_eq_abs, abs_mul, abs_neg, abs_add_le, hBF t ht, hBF t ht, isMaxOn_iff.1 hm t ht]) x hx) $ mul_le_mul_of_nonneg_left (by simpa using hx.2) $ by positivity
  simp only [show f 0 = 1 by
    simp_all +zetaDelta
    field_simp, norm_eq_abs] at hd
  have h5 : 0 ≤ ε*G := by positivity
  have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hQ' hG) h5
  refine ⟨by nlinarith, fun τ hz ↦ ⟨by nlinarith [hd τ hz, hd c' hc, abs_sub_abs_le_abs_sub (f c') 1, abs_one (α := ℝ)], fun i j ↦ key ?_, fun i j ↦ key $ le_trans (O _ (hmap hz) ..) $ by linarith [hE _ $ hmap hz], ?_, ?_⟩⟩
  grw [abs_mul, abs_of_pos he', hBF τ hz]
  linarith
  all_goals
    rw [div_sub' h0.ne']
    apply key
  rw [mul_one, ← hb0]
  rotate_left
  rw [← hk0]
  all_goals exact le_trans (K _ _ τ hz) $ by linarith

include hparent in
theorem physical_matrix_errors :
    let e := 16*(ε*Θ*(4*G)^2+d)
    let F := rescaledFrame M m v t0 a ε
    let K τ := frameSkew $ rescaledFrame B m v t0 a ε τ
    let U τ := scaledVelocityEntry a ε fun i j ↦ F τ i j + K τ i j
    ε ≤ e ∧ ∀ τ ∈ EvolutionInterval Θ,
      (∀ i j, |scaledRayEntry a ε (F τ) (K τ) i j - idealRayEntry β i j| ≤ 4*e) ∧
      (∀ i j, |scaledVelocityEntry a ε (F τ) i j - idealVelocityEntry β i j| ≤ 3*e) ∧
      (∀ j, |U τ 0 j - idealUnprojectedEntry 0 j| ≤ 5*e ∧
        |U τ 1 j - idealUnprojectedEntry 1 j| ≤ 5*e) := by
  obtain ⟨h1, h2⟩ := by
    apply physical_motion_errors ha he' hQ'
    all_goals assumption
  use h1
  intro τ hz
  specialize hmap hz
  rcases h2 τ hz with ⟨_, q1, q2, _⟩
  unfold rescaledFrame rescaledShear scaledRayEntry frameSkew rayScale idealRayEntry scaledVelocityEntry idealVelocityEntry idealUnprojectedEntry at *
  have E {x y} : abs x ≤ y → |ε * x| ≤ y := by
    intro
    rw [abs_mul, abs_of_pos he']
    nlinarith [abs_nonneg x]
  have d1 i j := E $ q1 i j
  have d2 i j := E $ q2 i j
  have d3 i j := E $ d2 i j
  simp [forall_fin_succ, abs_le, -abs_mul, parentEntry, div_eq_inv_mul, ne_of_gt he', hparent _ hmap, frameMatrix_parent, unit_norm, unit_inner_zero, hm0 _ hmap, hv0 _ hmap, hmv _ hmap] at *
  generalize a⁻¹ = b at *
  split_ands
  all_goals linarith

end EulerPacketMovingFrame
end

open Fin EulerCylinderCoverDescent EulerGevreyCorrectionSourceBounds EulerCylinderCoordinates EulerCylinderPhysicalTensor EulerAllOrderDriftCorrection EulerCylinderGraphTrace EulerCylinderSmoothOrbit EulerGraphPressurePotential EulerCylinderMeasureDescent EulerPacketFiveCost EulerPeriodicProfile EulerAllOrderDriftCorrection.Budget
variable {T : ℝ} (hT : 0 < T) (A : Data T) (D : Data U) (B : Budget hT A) {raw raw_t : VectorField} (G : Field T raw) (H : Field T raw_t)
-- Merged_InverseMapJetContinuity

-- Merged_PacketInitializedExactLifted
/-! Source budgets and the actual initialized residual construct exact
corrected lifted packets at every sufficiently large frequency. -/



-- Merged_PacketInverseFlowGevrey

/-!
# The actual inverse parent flow preserves source Gevrey regularity

The inverse derivative bounds are derived from the prescribed deformation
and its determinant-one cofactor identity.  Neither inverse-flow jets nor
inverse-deformation jets are independent assumptions.
-/

/-!
# The actual inverse parent flow preserves source Gevrey regularity

The inverse derivative bounds are derived from the prescribed deformation
and its determinant-one cofactor identity.  Neither inverse-flow jets nor
inverse-deformation jets are independent assumptions.
-/

def EulerPacketInverseFlowGevrey.sourceInverseRadius (C R : ℝ) := 1 + 18*C^2*R






/-! The actual inverse parent flow needs only continuity as an input.
Its differentiability, smooth spatial slices, and jointly continuous
spatial jets follow from the prescribed Jacobian and inverse identities. -/
















-- Merged_PacketInverseFlowContinuity

-- Merged_PacketContinuousInverse

-- Merged_PacketInverseFlowSobolevBound

-- Merged_FieldTowerGraphGevrey


theorem EulerCylinderPhysicalTensor.frequencyFactor_le_linear k (hk : 1 ≤ k) m :
    frequencyFactor k m ≤
      norm coordinateEquiv.symm.toContinuousLinearMap*(1+norm m)*k := by
  rw [frequencyFactor, abs_of_nonneg $ by linarith, mul_assoc]
  bound

namespace EulerAllOrderCorrectionData.FieldTower
variable (A : FieldTower T)

/-- Trace a word using its value and one more angular derivative. -/
def traceWordPath k m n (w : Fin n → LiftAxis) : {u : IccPath T (Lp Vector3 2 volume) // ∀ t,
    u t =ᵐ[volume]
      (fun x ↦ iteratedFieldDerivative w (pointField A t) $ cylinderGraph k m x) ∧
    ‖u t‖ ≤ √(2/period+2*period)*‖realization A (n+1) t‖} := by
  let θ x : AddCircle period := ↑(k*inner ℝ m x)
  have htheta : Continuous θ := by fun_prop
  have wordAE {i} j (hi : i ≤ n+1) t :
      (wordOperator ⟨⟨i, Nat.lt_succ_of_le hi⟩, j⟩).compLeftContinuous ℝ _
        (realization A _) t =ᵐ[liftMeasure] iteratedFieldDerivative j (pointField A t) :=
    word_ae _ hi j _ (value_eq A _ t ▸ pointField_ae A t) $ pointField_smooth _ t
  have h := wordAE (cons 0 w) le_rfl
  simp_all only [iteratedFieldDerivative_succ, cons_zero, standardDirection_zero]
  have hs t := iteratedFieldDerivative_smooth w _ $ pointField_smooth A t
  have hu := wordAE w n.le_succ
  use graphPath _ _ _ hs hu h θ htheta
  intro t
  have hae := graphPathValue_ae _ _ _ hs hu h θ htheta t
  use hae
  have := period_pos.out
  apply le_of_sq_le_sq $ (graph_norm_sq_le _ (hs t) (hu t) (h t) θ htheta hae).trans _
  positivity
  rw [mul_pow, sq_sqrt, add_mul]
  gcongr
  any_goals apply word_norm_le
  positivity


variable (k : ℝ) (m : Vector3) (n : ℕ) (t : EvolutionInterval T)
def physicalPointField :=
  physicalField k m $ pointField A t

theorem physicalPointField_smooth :
    ContDiff ℝ ∞ $ physicalPointField A k m t :=
  physicalField_contDiff k m $ pointField_smooth _ t

def physicalTensorPath :
    IccPath T $ Lp (CMLM n Vector3 Vector3) 2 (volume : Measure Vector3) :=
  let u w := (traceWordPath A k m n w).1
  let htrace w t := ((traceWordPath A k m n w).2 t).1
  let jet t := physicalTensorLp k m _ (pointField_smooth A t) n (u · t) (htrace · t)
  ⟨jet, continuous_iff_continuousAt.2 fun t ↦
  have smooth r := contDiff_infty.1 (physicalPointField_smooth A k m r) n
  have hA := pointField_smooth A
  tendsto_sub_nhds_zero_iff.1 $ squeeze_zero_norm (fun s ↦ by
    simpa only [jet, physicalTensorLp, ← MemLp.toLp_sub, Lp.norm_toLp,
      ← physicalPointField.eq_def, ← iteratedFDeriv_sub (smooth s) $ smooth t] using! (physicalTensor_memLp_and_bound k m (pointField A s-pointField A t)
      (fun x ↦ (hA s x).sub $ hA t x) n
      _ fun w ↦
        (Lp.coeFn_sub ..).trans $ ((htrace w s).sub $ htrace w t).trans $
          .of_eq $ EulerMollifierUniform.word_sub w (hA s) (hA t) ▸ rfl).2) $
    Continuous.tendsto' (by fun_prop) t 0 $ by simp⟩

theorem physicalTensorValue_ae :
    physicalTensorPath A k m n t =ᵐ[volume]
      iteratedFDeriv ℝ n (physicalPointField A k m t) := by
  dsimp [physicalTensorPath]
  apply MemLp.coeFn_toLp

theorem physicalTensor_memLp :
    MemLp (iteratedFDeriv ℝ n $ physicalPointField A k m t) 2 volume :=
  (Lp.memLp _).ae_eq $ physicalTensorValue_ae ..

def zeroGraphField :=
  SmoothL2Field.mk (physicalPointField A 1 0 t) (physicalPointField_smooth A ..) fun _ ↦ physicalTensor_memLp A ..

def zeroGraphCoefficient :=
  A.toSmoothTimeField.precompLinear $ inl ℝ Space ℝ

variable (x : Space)
@[simp] theorem zeroGraphField_apply :
    zeroGraphField A t x=pointField A t (coveringMap (x,0)) := by
  simp [zeroGraphField, physicalPointField, physicalField, cylinderGraph]
  rfl

@[simp] theorem zeroGraphCoefficient_apply :
    zeroGraphCoefficient A t x=zeroGraphField A t x := by
  simp
  rfl

theorem zeroGraphField_jetLp_continuous :
    Continuous fun t ↦ (zeroGraphField A t).jetLp n :=
  (physicalTensorPath ..).continuous

end EulerAllOrderCorrectionData.FieldTower
-- Merged_SmoothCylinderGevrey
section
open EulerSmoothBanachFlow SmoothTimeField EulerChildParticleFieldBounds EulerGevreyJetCompositionLp EulerFinitePathTensor EulerSmoothFlowGevrey

open EulerGraphInvariantFlow EulerPhysicalGraphGevrey
structure EulerPhysicalGraphFlowBounds.Data (T : ℝ) where
  time_nonneg : 0 ≤ T
  (A A₁ : SmoothTimeField (EvolutionInterval T) LiftTangent LiftTangent)
  time_derivative : TimeDerivative T time_nonneg A A₁
  periodic : ∀ (c : zmultiples period) t z, A t (z.1,c+z.2)=A t z
  periodic_time : ∀ (c : zmultiples period) t z, A₁ t (z.1,c+z.2)=A₁ t z
  divergence : ∀ t z,
    LinearMap.trace ℝ LiftTangent (fderiv ℝ (A t) z)=0
  (B R C₁ : ℝ)
  B_nonneg : 0 ≤ B
  R_pos : 0 < R
  C₁_nonneg : 0 ≤ C₁
  small : B*R*T ≤ 1/8
  sup_bound : ∀ n, ‖A.jet n‖ ≤ B*R^n*n.factorial^2
  lp_bound : ∀ t, JetLpBound (A t) B R
  lp_bound_time : ∀ t, JetLpBound (A₁ t) C₁ R
variable (G : EulerPhysicalGraphFlowBounds.Data T) (k m) (hgraph : ∀ t z, graphConstraint k m (G.A t z)=0) (ell : ℝ) (hell : 0 < ell)
namespace EulerPhysicalGraphFlowBounds.Data
theorem flow_deck hT
    (A : SmoothTimeField (EvolutionInterval T) LiftTangent LiftTangent)
    (hA : ∀ (c : zmultiples period) t z, A t (z.1,c+z.2)=A t z) t (c : zmultiples period) z :
    (flowData hT A).flow 0 t (z.1,c+z.2) = (((flowData hT A).flow 0 t z).1,c+((flowData hT A).flow 0 t z).2) :=
  let F := flowData hT A
  congrFun (F.flow_unique 0 _ _ (fun r ↦ ((hasFDerivAt_fst.prodMk $ hasFDerivAt_snd.const_add _).comp_hasDerivAt r $ F.flow_hasDerivAt 0 r z).congr_deriv (hA c _ _).symm) $ by simp).symm t
variable (t : EvolutionInterval T) (x : Vector3)

def velocityRadius := flowRadius G.B G.R T G.R
def accelerationRadius := flowRadius G.B G.R T $ 6*R G
def accelerationAmplitude := G.C₁+3*G.B^2*G.R

theorem velocityRadius_nonneg : 0 ≤ velocityRadius G := by
  cases G
  unfold velocityRadius flowRadius
  positivity

theorem accelerationRadius_nonneg : 0 ≤ accelerationRadius G := by
  cases G
  unfold accelerationRadius flowRadius
  positivity

theorem accelerationAmplitude_nonneg : 0 ≤ accelerationAmplitude G := by
  cases G
  unfold accelerationAmplitude
  positivity

theorem accelerationField_deck (c : zmultiples period) z :
    accelerationField T G.A G.A₁ t (z.1,c+z.2)=accelerationField T G.A G.A₁ t z := by
  have := @fderiv_comp_add_left ℝ _ _ _ _ _ _ _ (A G t) z (0,c)
  simp_all [Prod.add_def, accelerationField, periodic, periodic_time]

open Measure Function EulerLpParameterIntegral in
theorem cylinder_bounds : JetLpBound (displacement T G.time_nonneg G.A t) (T*G.B) G.velocityRadius ∧ JetLpBound (materialVelocity T G.time_nonneg G.A t) G.B G.velocityRadius ∧ JetLpBound (materialAcceleration T G.time_nonneg G.A G.A₁ t) G.accelerationAmplitude G.accelerationRadius := by
  have := accelerationField_deck G t
  cases G
  rename_i hT A A1 _ hA _ hdiv B R C1 hB hR hC1 hsmall hb hLp hLp1
  unfold velocityRadius accelerationAmplitude flowRadius
  have hk (s : EvolutionInterval T) {f : LiftTangent → LiftTangent} (hf : ContDiff ℝ ∞ f) (hperiod : ∀ (c : zmultiples period) z, f (z.1,c+z.2)=f z) {C S} (hLp : JetLpBound f C S) (hC : 0 ≤ C := by positivity) (hS : 0 ≤ S := by positivity) : JetLpBound (f ∘ (flowData hT A).forward s) C $ flowRadius B R T S := by
    intro n
    set Φ := (flowData hT A).forward s
    have e q : jetSeries (f ∘ Φ) q n = (jetSeries f $ coveringMap $ Φ $ sectionPoint q).taylorComp (jetSeries Φ q) n :=
      funext (jetSeries_cover f hperiod · $ Φ $ sectionPoint q) ▸ iteratedFDeriv_comp hf.contDiffAt (forward_contDiff ..).contDiffAt natCastLeInftyPS
    apply funext e ▸ composition_memLp_and_bound _ n (funext e ▸ jetSeries_aestronglyMeasurable (hf.comp $ forward_contDiff ..) n) _ _ _ _ hC _ _ hS ..
    rcases forward_measurePreserving T hT A hdiv (volume.prod volume) s with hf
    rcases flow_deck hT A hA s with hd
    have hcd c z := (congrArg _ $ hd c z).trans $ coveringMap_deck c _
    have cmp : MeasurePreserving coveringMap (volume.restrict $ Prod.snd ⁻¹' Ioc 0 (0+period)) liftMeasure := by
      rw [← univ_prod, volume_eq_prod, ← prod_restrict, restrict_univ]
      exact (MeasurePreserving.id volume).prod $ AddCircle.measurePreserving_mk period 0
    rcases (cmp.measurable.comp hf.measurable).comp sectionPoint_measurable with hg
    let := deckAction
    rcases (isAddFundamentalDomain_Ioc period_pos.out 0).preimage_of_equiv (quasiMeasurePreserving_snd (μ := (volume : Measure Vector3))) bijective_id fun _ _ ↦ rfl with hfd
    have := @MeasurableConstVAdd.mk _ _ deckVAdd _ fun _ ↦ measurable_id.prodMap $ measurable_const_add _
    have := @VAddInvariantMeasure.mk _ _ deckVAdd _ volume fun c s hs ↦ ((MeasurePreserving.id _).prod $ measurePreserving_add_left volume _).measure_preimage hs.nullMeasurableSet
    use hg
    ext S hS
    have := cmp.measurable hS
    erw [map_apply hg hS, ← cmp.measure_preimage (hg hS).nullMeasurableSet, ← cmp.measure_preimage hS.nullMeasurableSet, restrict_apply this, restrict_apply' $ measurable_snd measurableSet_Ioc, preimage_congr $ descend_cover _ $ fiber_constant_of_deck _ hcd]
    exact (hfd.measure_set_eq (hfd.preimage_of_equiv hf.quasiMeasurePreserving bijective_id hd) (hf.measurable this) (preimage_congr (s := S) $ hcd ·)).trans $ hf.measure_preimage (this.inter $ measurable_snd measurableSet_Ioc).nullMeasurableSet
    all_goals intros
    any_goals positivity
    exact (hLp _).1
    exact (hLp _).2
    apply forward_positive_bound
    all_goals assumption
  have hv s := hk s (A.smooth s) (hA · s) $ hLp s
  use ?_, hv t, hk t (accelerationField_contDiff ..) this ?_
  intro n
  have := intervalIntegral_memLp_and_bound t t.2.1 _ _
    (((show Continuous (velocityJetPath hT A n) from (tensorPathMap n).continuous.comp $ (velocityFamily_contDiff ..).continuous_iteratedFDeriv natCastLeInftyPS).snd'.eval (continuous_projIcc (h := hT)).fst').comp_aestronglyMeasurable (measurable_id.prodMap sectionPoint_measurable).aestronglyMeasurable)
    _ ?_ $ .of_forall fun s ↦ by
      simpa [jetSeries, descend, velocityJetPath_apply, comp_def, flowRadius] using hv _ n
  simpa [jetSeries, descend, ← displacementJetPath_apply, displacementJetPath_integral, extendPath, realIntegral, mul_assoc] using this.imp_right (·.trans $
    mul_le_mul_of_nonneg_right t.2.2 $ by positivity)
  positivity
  intro n
  have := A.smooth t
  rcases (contDiff_infty_iff_fderiv.1 this).2 with hf
  rcases hf.clm_apply this with hg
  have ⟨hp,hn⟩ := clm_apply_memLp_and_bound _ _ _ hf this n (jetSeries_aestronglyMeasurable hg n) (6*R) (B*R) B ?_ ?_ hB 0 0
    ?_ ?_ ?_
  unfold jetSeries accelerationField
  simp [fun_iteratedFDeriv_add ((A1.smooth t).of_le natCastLeInftyPS) $ hg.of_le natCastLeInftyPS]
  rcases hLp1 t n with ⟨h1, h2⟩
  use h1.add hp
  apply le_trans $ eLpNorm_toReal_add_le _ h1 hp
  grw [h2, hn, pow_le_pow_left₀ hR.le (by linarith : R ≤ 6*R) n]
  simp [majorant]
  linarith
  positivity
  positivity
  all_goals intros
  grw [HasSupBound.derivative (field_jet_bound hb · t ·) hB hR.le _ _]
  rotate_left
  exact (hLp t _).1
  apply le_trans (hLp t _).2
  all_goals
    simp [majorant, mul_assoc]
    bound

attribute [local simp] EulerBoundedLipschitzFlow.Data.forward flow_deck periodic accelerationField_deck displacement_eq EulerPhysicalGraphGevrey.physicalField SmoothL2Field.scaleField EulerPhysicalL2Scaling.scale smul_sub graphMap_apply Prod.ext_iff physical_flow_cover
def displacementField :=
  physicalField _
    (by simp)
    (displacement_contDiff T _ G.A t) k m _ _
    (mul_nonneg G.time_nonneg G.B_nonneg) G.velocityRadius_nonneg
    (cylinder_bounds _ t).1
    ell hell $ fst ℝ Vector3 ℝ

def velocityField :=
  physicalField _
    (by simp)
    ((G.A.smooth t).comp $ forward_contDiff T _ _ t)
    k m _ _ G.B_nonneg G.velocityRadius_nonneg
    (cylinder_bounds _ t).2.1
    ell hell $ fst ℝ Vector3 ℝ

def accelerationFieldL2 :=
  physicalField _
    (by simp)
    ((accelerationField_contDiff T _ _ t).comp $ forward_contDiff T _ _ t) k m _ _
    G.accelerationAmplitude_nonneg G.accelerationRadius_nonneg
    (cylinder_bounds _ t).2.2
    ell hell $ fst ℝ Vector3 ℝ

include hgraph in
theorem displacementField_eq :
    displacementField G k m ell hell t x =
      displacement T G.time_nonneg (physicalCoefficient k m T G.A ell) t x := by
  simp [displacementField, hgraph, ne_of_gt hell]

def coverDisplacementCoefficient :=
  displacementCoefficient G.time_nonneg G.B_nonneg G.R_pos G.small G.sup_bound

@[simp] theorem coverDisplacementCoefficient_apply x :
    coverDisplacementCoefficient G t x = (flowData G.time_nonneg G.A).forward t x-x := rfl

def physicalDisplacementCoefficient :=
  physicalCoefficient k m T G.coverDisplacementCoefficient ell

def physicalVelocityCoefficient :=
  physicalCoefficient k m T (velocityCoefficient G.time_nonneg G.B_nonneg G.R_pos G.small G.sup_bound) ell

def physicalAccelerationCoefficient :=
  physicalCoefficient k m T (accelerationCoefficient G.time_nonneg G.B_nonneg G.R_pos G.small G.sup_bound G.A₁) ell

variable {k m ell} in
theorem physicalDisplacementCoefficient_time :
    TimeDerivative T G.time_nonneg
      (physicalDisplacementCoefficient G k m ell) $ physicalVelocityCoefficient G k m ell :=
  ((displacementCoefficient_time _ _ _ _ _).precompLinear _).map _

theorem physicalVelocityCoefficient_time :
    TimeDerivative T G.time_nonneg
      (physicalVelocityCoefficient G k m ell) $ physicalAccelerationCoefficient G k m ell :=
  ((velocityCoefficient_time G.time_derivative).precompLinear _).map _

theorem physicalDisplacementCoefficient_eq :
    physicalDisplacementCoefficient G k m ell t x = displacementField G k m ell hell t x := by
  simp [physicalDisplacementCoefficient, displacementField]

theorem physicalVelocityCoefficient_eq :
    physicalVelocityCoefficient G k m ell t x = velocityField G k m ell hell t x := by
  simp [physicalVelocityCoefficient, velocityField]
  rfl

theorem physicalAccelerationCoefficient_eq :
    physicalAccelerationCoefficient G k m ell t x = accelerationFieldL2 G k m ell hell t x := by
  show ell • (_ + G.A.derivativeField t _ _).1 = _
  erw [add_sub_cancel, derivativeField_eq]
  rfl

end EulerPhysicalGraphFlowBounds.Data

/-- Coordinate fields used by the Sobolev bound and the smooth particle update. -/
abbrev EulerPhysicalChildFields.FieldsMatch (D V W : _ → SmoothL2Field Space) (E : EvolutionInterval T → Data) :=
  ∀ t, (E t).parentDisplacement=D t ∧ (E t).parentVelocity=V t ∧ (E t).parentAcceleration=W t ∧
    (E t).displacement=G.displacementField k m ell hell t ∧
    (E t).velocity=G.velocityField k m ell hell t ∧
    (E t).acceleration=G.accelerationFieldL2 k m ell hell t

end

-- Merged_AllOrderDriftGraph
open EulerPacketInverseFlowGevrey


def EulerPacketCorrectionConstants.correctionBase := metricAmplification D.inverseBound⁻¹/2

namespace EulerPacketPhysicalGevrey
variable (R C S : ℝ) (n : ℕ)

def physicalRadiusCost :=
  sourceInverseRadius C R*(9*C^2*(R+
    norm coordinateEquiv.symm.toContinuousLinearMap*(1+norm D.m₀)*S)+2)

def physicalFixedCost :=
  3*C*(physicalRadiusCost D R C S)^n*n.factorial^2

variable {D} in
theorem force κ {k R C A S} (hR : 0 ≤ R) (hC : 0 ≤ C) (hA : 0 ≤ A) (hS : 0 ≤ S)
  (hdet : ∀ t x, (operatorMatrix $ D.F t x).det = 1)
  (hF : EulerPacketCorrectionPrimitive.JetBound D.F.field R C)
  {Y : D.SpatialMap} {t} (hY : ∀ x, HasFDerivAt (Y t) (D.FInv t $ Y t x) x) (hk : 1 ≤ k) {e : _ → LiftDomain → Space} (he : ∀ t x, ContDiff ℝ ∞ $ localFieldLift (e t) x)
  (hb : ∀ n t x, (∑ w : Fin n → LiftAxis, ‖iteratedFieldDerivative w (e t) x‖) ≤
    A*S^n*n.factorial^2) {L : _ → Space → EndSpace} (hL : ∀ t, ContDiff ℝ ∞ $ L t) {C'} (hC' : 0 ≤ C')
  (hcoeff : HasUniformSpatialMajorant L R C') {B'} (hB : abs κ *3*C'*A ≤ B') {x} :
    ‖fderiv ℝ (fun y ↦ κ • L t (Y t y) (physicalField k D.m₀ (e t) $ Y t y)) x‖ ≤
      B'*physicalRadiusCost D R C S*k := by
  rcases physicalField_contDiff k D.m₀ $ he t with hf
  have := frequencyFactor_nonneg k D.m₀
  let r := R+frequencyFactor k D.m₀*S
  rcases coefficientInverse_bound hdet D.inverse_left hR hC hF 0 t with hi
  simp [majorant] at hi
  erw [(((((hL t).clm_apply hf).differentiable nofun _).hasFDerivAt.comp x $ hY x).const_smul κ).fderiv, norm_smul]
  grw [opNorm_comp_le, hi, ← norm_iteratedFDeriv_one,
    clm_apply_bound (hL t) hf (R := r) _ hC' hA (d := 0) (e := 0) _ _]
  simp [majorant]
  linarith [mul_le_mul hB (show 9*C^2*r ≤ physicalRadiusCost D R C S*k by
    unfold r physicalRadiusCost sourceInverseRadius
    grw [← le_mul_of_one_le_left _ $ le_add_of_nonneg_right _, frequencyFactor_le_linear k hk]
    nlinarith [mul_nonneg hR $ sq_nonneg C]
    all_goals positivity) (by positivity) $ le_trans' hB $ by positivity]
  positivity
  all_goals intro j y
  grw [hcoeff]
  unfold majorant
  bound
  unfold majorant r
  grw [physicalTensor_norm_le $ he t, hb, ← le_add_of_nonneg_left hR]
  ring_nf
  rfl

end EulerPacketPhysicalGevrey

open EulerPacketPhysicalGevrey
namespace EulerAllOrderDriftCorrection
/-- The output fields and all their properties are conclusions of the
constructed correction and the verified approximate residual. -/
structure ExactLiftedPacket where
  (velocity pressure : FieldTower T)
  zero_initial_correction : ∀ q,
    velocity.realization q ⟨0,le_rfl,hT.le⟩-A.approximation.realization q ⟨0,le_rfl,hT.le⟩=0
  divergence : ∀ t, velocity t ∈ divergenceFreeSpace A.κ A.direction
  gradient : ∀ t, pressure t ∈ gradientSpace A.κ A.direction
  equation : ∀ q hq t (ht : t ∈ Ioo 0 T),
    let s : EvolutionInterval T := ⟨t,ht.1.le,ht.2.le⟩
    HasDerivAt (extendPath hT.le $ velocity.realization q)
      (-nonlinearity A hq s (velocity.realization (q+1) s) -
        coefficientSobolevOperator (A.metric.jet q s) (pressure.realization q s)) t

variable {hT A} (R : ApproximationResidual hT A)
theorem fieldTower_hasDerivWithinAt q t :
    HasDerivWithinAt (extendPath hT.le $ B.fieldTower.realization q) (B.timeDerivativeTower.realization q t) (EvolutionInterval T) t :=
  EulerInjectivePathDerivative.hasDerivWithinAt_of_injective_map (valueOperator q) value_injective _ _ _ _ (fun r hr ↦ by unfold extendPath; exact projIcc_of_mem _ (Ioo_subset_Icc_self hr) ▸ sol_eq B _ le_add_self r hr) t

def exactPacketOfResidual :
    ExactLiftedPacket hT A :=
  ⟨correctedFieldTower B, R.pressure.add B.pressureTower,
    by
      intro
      erw [add_sub_cancel_left, fieldTower_initial],
    correctedFieldTower_divergence B,
    fun t ↦ add_mem (R.gradient t) $ A.pressure_mem_gradient le_rfl _ _,
    fun q hq t ht ↦ ((R.equation q hq t ht).add $ (fieldTower_hasDerivWithinAt B q ⟨t, Ioo_subset_Icc_self ht⟩).hasDerivAt $ by simpa).congr_deriv $ by
      erw [← source_eq_timeDerivativeTower _ hq, Data.source_sobolev, residual_cancellation, pressure_eq_realization]
      rfl⟩
variable (R ρ : ℝ)
def ExactLiftedPacket.pointTimeDerivative (S : ExactLiftedPacket hT A) t x :=
  -pointNonlinearity A S.velocity t x -
    A.metric t x (S.pressure.pointField t x)

def Budget.packetCoefficient :=
  G.toSmoothTimeField.add B.fieldTower.toSmoothTimeField

section
variable (hG : A.approximation = G.toFieldTower) (t x)
include hG
theorem Budget.packetCoefficient_eq_corrected :
    packetCoefficient B G t x = B.correctedFieldTower.pointField t (coveringMap x) := by
  rw [correctedFieldTower, FieldTower.add_pointField, hG]
  rfl

theorem Budget.liftedPacketCoefficient_eq_corrected :
    ((packetCoefficient B G).map $ liftedDirection A.κ A.direction) t x =
      transportDirection A.κ A.direction (B.correctedFieldTower.pointField t $ coveringMap x) :=
  packetCoefficient_eq_corrected B G hG t x ▸ rfl

end
theorem Budget.packetCoefficient_timeDerivative (h : TimeDerivative hT.le G H) :
    SmoothTimeField.TimeDerivative T hT.le (packetCoefficient B G)
      $ H.toSmoothTimeField.add B.timeDerivativeTower.toSmoothTimeField :=
  .add (pointField_hasDerivWithinAt G.orbit H.orbit h · $ coveringMap ·) fun t x ↦ by simpa [SmoothTimeField.realField, extendPath, FieldTower.pointField, Function.comp_def] using (pointEvaluation $ coveringMap x).hasFDerivAt.comp_hasDerivWithinAt _ $ fieldTower_hasDerivWithinAt B 3 t

def liftedInputConstant  := 1 + sobolevEmbeddingConstant 3

def liftedInputRadius :=
  1 + norm coordinateEquiv.symm.toContinuousLinearMap * (R + ρ⁻¹)

theorem liftedInputConstant_one_le : 1 ≤ liftedInputConstant :=
  le_add_of_nonneg_right $ sobolevEmbeddingConstant_nonneg 3

theorem liftedInputRadius_pos (hR : 0 ≤ R) (hr' : 0 < ρ) :
    0 < liftedInputRadius R ρ := by
  unfold liftedInputRadius
  positivity

def physicalInputRadius R Rt ρ :=
  max (liftedInputRadius R ρ) $ liftedInputRadius Rt ρ

def physicalInputSize k C0 Cn Ev :=
  liftedInputConstant*((C0+Cn)/k+2*Ev)

variable {H} in
open SmoothTimeField FieldTower EulerLpFiniteTensor BoundedContinuousFunction EulerClassicalDivergence ContinuousMultilinearMap in
def Budget.physicalFlowData
    (hGfield : A.approximation = G.toFieldTower) (htime : TimeDerivative hT.le G H)
    {k R Rt ρ C0 Cn} Ch {Ev Et : ℝ}
    (hk : 1 ≤ k) (hk' : A.κ = k⁻¹) (hm : norm A.direction ≤ 1)
    (hR : 0 ≤ R) (hRt : 0 ≤ Rt) (hr' : 0 < ρ)
    (hC0 : 0 ≤ C0) (hCn : 0 ≤ Cn) (hCh : 0 ≤ Ch) (hEv : 0 ≤ Ev) (hEt : 0 ≤ Et)
    (hG : G.WordBound 6 R C0 0)
    (hN : (G.map $ normalComponentMap A.direction).WordBound 6 R (Cn/k) 0)
    (hH : H.WordBound 6 Rt Ch 0)
    (hE : ∀ n t, weightedNorm 6 n ρ
      (B.fieldTower.realization (n+6) t) ≤ Ev)
    (hEtower : ∀ n t, weightedNorm 6 n ρ
      (B.timeDerivativeTower.realization (n+6) t) ≤ Et)
    (hsmall : physicalInputSize k C0 Cn Ev * physicalInputRadius R Rt ρ * T ≤ 1/8) :
    EulerPhysicalGraphFlowBounds.Data T := by
  unfold physicalInputSize at hsmall
  let L := liftedDirection A.κ A.direction
  let lifted := (packetCoefficient B G).map L
  let N := normalComponentMap A.direction
  let GN := G.map N
  have := liftedInputConstant_one_le
  have htl : norm L ≤ 2 := by simp [L, liftedDirection, norm_smul]; bound [A.scale_bound]
  have pw n t x : ‖lifted.jet n t x‖ ≤ k⁻¹ * ‖G.toSmoothTimeField.jet n t x‖ + ‖GN.toSmoothTimeField.jet n t x‖ + 2 * ‖B.fieldTower.toSmoothTimeField.jet n t x‖ := by
    rw [GN.toSmoothTimeField.jet_eq, show ⇑(GN.toSmoothTimeField t) = G.toSmoothTimeField.map N t from funext $ by simp [Field.toSmoothTimeField_apply], ← jet_eq]
    exact (congrArg norm $ map_add (compContinuousMultilinearMapL ℝ _ _ _ L) _ _).trans_le $ norm_add_le_of_le (opNorm_le_bound (M := _ + ‖N.compContinuousMultilinearMap _‖) (by positivity) fun v ↦ by
      grw [add_mul, mul_assoc, ← ContinuousMultilinearMap.le_opNorm, ← ContinuousMultilinearMap.le_opNorm]
      simp [L, N, liftedDirection, norm_smul, scalarEmbed, unitVector_norm, hk', abs_of_nonneg $ zero_le_one.trans hk]
      positivity) $ (L.norm_compContinuousMultilinearMap_le _).trans $ by gcongr
  let c := norm coordinateEquiv.symm.toContinuousLinearMap
  let M := physicalInputRadius R Rt ρ
  have cb {Y P a r F n} (h : P ∧ Y ≤ c^n * (a*(r^n*F))) : P ∧ Y ≤ a*(c*r)^n*F :=
    h.imp_right (le_of_le_of_eq · $ by ring)
  have per {X Y : FieldTower T} c t x := congrArg (L ∘ (X.pointField t + Y.pointField t)) $ coveringMap_deck c x
  refine ⟨_, lifted, _,
    (packetCoefficient_timeDerivative B G H htime).map _,
    per,
    per,
    fun t x ↦ by
      erw [funext $ liftedPacketCoefficient_eq_corrected B G hGfield t, fderiv_comp x L.differentiableAt $ (coverField_contDiff $ FieldTower.pointField_smooth _ t).differentiable nofun x, LinearMap.trace_comp_comm', ← toLinearMap_comp, ← coordinateTrace_eq_linearTrace, coverField_fderiv]
      simpa [coordinateTrace, L, liftedDirection, inner_single_right] using! divergenceFree_classical_divergence_zero _ _ _ (correctedFieldTower_divergence B t) _ (FieldTower.pointField_ae _ t) (FieldTower.pointField_smooth _ t) _,
    _, M, 2*liftedInputConstant*(Ch+Et), by positivity, ?_, by positivity, hsmall, ?_, ?_, ?_⟩
  all_goals obtain ⟨hRm, hRM, hTM, hrM⟩ : 0 < M ∧ c*R ≤ M ∧ c*Rt ≤ M ∧ c*ρ⁻¹ ≤ M := by
              unfold c M physicalInputRadius liftedInputRadius
              refine ⟨by positivity, le_max_of_le_left ?_, le_max_of_le_right ?_, le_max_of_le_left ?_⟩ <;> exact sub_nonneg.1 $ by ring_nf; positivity
  assumption
  · exact fun n ↦ (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ norm_le_of_nonempty.2 fun x ↦ by
      have J {X : FieldTower T} {a r} (h : blockNorm (toJet $ X.realization (n+6) t) 6 n ≤ a*majorant r 0 n) :
          ‖X.toSmoothTimeField.jet n t x‖ ≤ sobolevEmbeddingConstant 3*a*(c*r)^n*n.factorial^2 :=
        X.toSmoothTimeField.jet_eq .. ▸ (coverField_tensor_norm_le n (pointField_smooth X t) x).trans (by grw [pointField_wordSum_le_block X le_add_self le_rfl h]; unfold c majorant; ring_nf; rfl)
      grw [pw]
      unfold Field.toSmoothTimeField
      grw [J $ G.toFieldTower_blockNorm_le le_rfl t $ hG n, J $ GN.toFieldTower_blockNorm_le le_rfl t $ hN n, J $ le_of_le_of_eq (block_le_weighted le_rfl hr' $ hE n t) $ mul_assoc .., show _ ≤ liftedInputConstant from le_add_of_nonneg_left zero_le_one, hRM, hrM]
      linear_combination
  · intro t n
    rcases cb $ coverTensor_le_block $ G.toFieldTower_blockNorm_le le_rfl t $ hG n with ⟨hF, h1⟩
    rcases cb $ coverTensor_le_block $ GN.toFieldTower_blockNorm_le le_rfl t $ hN n with ⟨hN', h3⟩
    rcases cb $ coverTensor_le_block $ le_of_le_of_eq (block_le_weighted le_rfl hr' $ hE n t) $ mul_assoc .. with ⟨hG', h2⟩
    refine (finite_weighted_domination _ .univ _ (jetSeries_aestronglyMeasurable (smooth _ t) n) ![_, _, _] (by simp [forall_fin_succ]; exact ⟨hF, hN', hG'⟩) ![k⁻¹, 1, 2] (by simp [forall_fin_succ]; positivity) fun q ↦ by simpa [sum_univ_three, jet_eq] using! pw ..).imp_right (·.trans ?_)
    simp [sum_univ_three]
    grw [h1, h2, h3, hRM, hrM, ← this]
    linear_combination
  intro t n
  rcases cb $ coverTensor_le_block $ H.toFieldTower_blockNorm_le le_rfl t $ hH n with ⟨hF, h1⟩
  rcases cb $ coverTensor_le_block $ le_of_le_of_eq (block_le_weighted le_rfl hr' $ hEtower n t) $ mul_assoc .. with ⟨hG, h2⟩
  have pt x : ‖((H.toSmoothTimeField.add B.timeDerivativeTower.toSmoothTimeField).map L).jet n t x‖ ≤ 2 * (‖H.toSmoothTimeField.jet n t x‖ + ‖B.timeDerivativeTower.toSmoothTimeField.jet n t x‖) :=
    (L.norm_compContinuousMultilinearMap_le _).trans $ mul_le_mul htl (norm_add_le ..) (norm_nonneg _) zero_le_two
  refine (finite_norm_domination _ .univ _ (jetSeries_aestronglyMeasurable (smooth _ t) n) (g := ![_, _]) (by simp [forall_fin_succ]; exact ⟨hF, hG⟩) _ zero_le_two fun q ↦ by simpa [jet_eq] using! pt _).imp_right (·.trans ?_)
  simp
  grw [h1, h2, hTM, hrM, ← this]
  linear_combination

open EulerCanonicalGraphPotential
variable {A : Data D.T} (B : Budget D.T_pos A)
def Budget.physicalPotential k (Y : D.SpatialMap) t x :=
  radialPotential (fun y ↦ A.κ • B.pressureTower.pointField t (cylinderGraph k A.direction y)) $ Y t x

def weightedPhysicalGradientCost R CF ρ Cw :=
  (1+9*CF)*physicalFixedCost D R CF ρ⁻¹ 1*(sobolevEmbeddingConstant 3*Cw)

theorem Budget.physicalPotential_gradient (X Y : D.SpatialMap)
    (hX : ∀ t x, HasFDerivAt (X t) (D.F t x) x) (hXY : ∀ t x, X t (Y t x) = x)
    (hY : Continuous $ Function.uncurry Y) k (hk : k*A.κ=1) t x :
    gradient (physicalPotential D B k Y t) x =
      A.κ • (D.FInv t $ Y t x).adjoint
        (B.pressureTower.pointField t $ cylinderGraph k A.direction $ Y t x) := by
  let p := pressureTower B
  have := p.pointField_joint_continuous
  rcases gradientSpace_has_graph_potential _ hk
    (A.pressure_mem_gradient le_rfl _ _) (p.pointField_ae t) $ p.pointField_smooth t with ⟨q, hq, hg⟩
  exact (gradient_pullback _ _ _ ((hX _ _).of_comp_of_leftInverse (by fun_prop) (hasFDerivAt_id x) (.of_forall $ hXY t) $ D.inverse_left _ _) $
    (radialPotential_smooth _ (by unfold cylinderGraph; fun_prop) q hq hg).differentiable nofun _).trans $ by simp_all [radialPotential_gradient _ (by unfold cylinderGraph; fun_prop) q hq hg]; rfl

end EulerAllOrderDriftCorrection

namespace EulerPacketGraphHessian

def angularDerivative (q : LiftTangent → ℝ) z :=
  fderiv ℝ q z (0,1)

theorem graph_decomposition  k (m v : Space) :
    graphMap k m v = (v,0)+(k*inner ℝ m v) • (0,1) := by
  simp [graphMap_apply]

variable {D} {q R0} (NB : NormalBudget D q R0)
def fastHessianCost R A :=
  sobolevEmbeddingConstant 3*A*NB.C^2*(NB.Rc+norm coordinateEquiv.symm.toContinuousLinearMap*R)

end EulerPacketGraphHessian

namespace EulerPacketPressure

def covectorGrades N m (a : ℕ → Profile) :=
  assemble N (fun i ↦ pressureGradient (a i).meanPressure+angularPressure m (a i).highPressure)
    $ fun i ↦ pressureGradient (a i).highPressure

variable {N} {a : ℕ → Profile} {support} (hT : 0 < T) (m) (G : ∀ i, i ≤ N → ProfileRegularity T hT.le support (a i)) {S R} (K : ∀ i, i ≤ N → PressureBudget T hT.le m (a i) S R i)
def covectorGradeField i : Field T $ covectorGrades N m a i :=
  Field.assembleFamily N (fun j ↦ _ + angularPressure m (a j).highPressure) _
    (fun j hj ↦ (K j hj).mean.add (K j hj).angular) (fun j hj ↦ (G j hj).pressure) i

end EulerPacketPressure
-- Merged_PacketCorrectionOutputPolynomial
namespace EulerPacketCorrectionOutput

/-! Uniform polynomial bounds for the actual correction, pressure and
time-derivative amplitudes at the retained radius. -/

variable {A : Type*} [CommSemiring A] (x : A) [Algebra ℝ A]

def baseModel :=
  (1+algebraMap ℝ A (sqrt 5461)*x)*algebraMap ℝ A (1/2)

def sourceEnvelope :=
  let v := velocity x x x
  let b := baseModel x
  let p := algebraMap ℝ A $ productConstant 3
  p*(2*v+b)*(8*inverseRadiusModel x*b)+1+(p*(48*v*x)+x+2*x*p*(2*v))*b+x*p*b^2

def outputEnvelope :=
  let s := sourceEnvelope x
  1+baseModel x+2*x*s+(1+2*x*(448*x+1))*s

variable (X : ℝ) (Kc : CorrectionCoefficientBudget D)

theorem output_components (hX : 0 ≤ X) :
    1 ≤ outputEnvelope X ∧ baseModel X ≤ outputEnvelope X ∧
    2*X*sourceEnvelope X ≤ outputEnvelope X ∧
    (1+2*X*(448*X+1))*sourceEnvelope X ≤ outputEnvelope X := by
  unfold outputEnvelope sourceEnvelope baseModel
  and_intros
  all_goals
    apply le_of_sub_nonneg
    ring_nf
    positivity [velocity_nonneg X hX hX, productConstant_nonneg 3]


theorem correction_output_bound {R H C X} (hR : 0 ≤ R) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (hRX : R ≤ X) (hHX : H ≤ X) (hCX : C ≤ X) (hi : D.inverseBound ≤ X)
    (hB : Kc.B ≤ X) (hM : Kc.M ≤ X) (hA0 : Kc.A0 ≤ X) (hA2 : Kc.A2 ≤ X)
    (hRc : Kc.Rc ≤ X) :
    let B := correctionBase D
    let S := sourceBound (2*velocity R H C) (12*velocity R H C*(4*R)) Kc.A0 Kc.A2 1
      B $ 8/initialRadius R Kc.M Kc.Rc*B
    let F := 2*Kc.M*S
    let G := (1+2*Kc.M*(448*Kc.B+1))*S
    let W := outputEnvelope X
    0 ≤ B ∧ 0 ≤ F ∧ 0 ≤ G ∧ B ≤ W ∧ F ≤ W ∧ G ≤ W := by
  intro B S
  rcases le_trans hR hRX with hX
  rcases velocity_nonneg H hR hC with hv0
  have hv : velocity R H C ≤ velocity X X X := by
    unfold velocity fixedVelocityGradeCost
    gcongr
  have := le_trans hv0 hv
  have hb0 : 0 ≤ correctionBase D := by
    unfold correctionBase metricAmplification Data.inverseBound
    positivity
  have hb : correctionBase D ≤ baseModel X := by
    unfold correctionBase metricAmplification baseModel
    simp [div_eq_mul_inv]
    gcongr
  have := le_trans hb0 hb
  rcases le_trans zero_le_one Kc.M_one_le with hMn
  have := Kc.Rc_nonneg
  have : 0 < initialRadius R Kc.M Kc.Rc := one_div_pos.2 $ by positivity
  have : (initialRadius R Kc.M Kc.Rc)⁻¹ ≤ inverseRadiusModel X := by
    simp [EulerPacketCorrectionScalar.initialRadius]
    nlinarith
  have : 12*velocity R H C*(4*R) ≤ 48*velocity X X X*X := by nlinarith
  have := productConstant_nonneg 3
  have := Kc.B_nonneg
  obtain ⟨h1, h2⟩ : S ≤ sourceEnvelope X ∧ 0 ≤ S := by
    unfold S sourceEnvelope sourceBound
    simp [div_eq_mul_inv]
    constructor
    gcongr
    positivity [Kc.A0_nonneg, Kc.A2_nonneg]
  rcases output_components X hX with ⟨-, hbo, hpo, hto⟩
  use hb0, by positivity, by positivity, le_trans hb hbo, le_trans' hpo $ by gcongr, le_trans' hto $ by gcongr

end EulerPacketCorrectionOutput

-- Merged_PacketLiftedParity
/-! The actual corrected lifted velocity is odd when its prescribed
correction data have the checked parity. Passing from L² symmetry to
the canonical point field supplies symmetry of the real flow coefficient. -/

-- Merged_PacketPrimaryPressureShear
variable [CompleteSpace U]
namespace EulerPacketForwardPrimary

variable (D : Data U) (Y : InitialData D)

abbrev forcing := homogeneousForcing D
abbrev vector := (forcing D).vector Y

end EulerPacketForwardPrimary

variable {D : Data U} {τ} {hTau : 0 < τ} {htT : τ < D.T}
  (B : InitialHistory D hTau htT) {δ : ℝ}
namespace EulerPacketPrimaryPressure

open EulerTransversePacketPrimary

variable (hd : 0 < δ) (ξ)

def coefficient a t x :=
  -(2*a*⟪D.normal t x,D.M t x (canonicalVelocity B ξ t x)⟫)/‖D.normal t x‖^2

variable (hs : tsupport innerCutoff ⊆ D.support) (a) (t : EvolutionInterval D.T) {x}

theorem scalar_second_deriv θ :
    deriv (deriv fun s ↦ (primaryWave htT B $
      initialData D hd (a • ξ) hs).scalar (t,x,s)) θ =
      coefficient B ξ a t x * deriv (profile δ) θ := by
  rw [← deriv_const_mul_field]
  congr! 2
  have := vector_factorization_scaled B ξ hd hs a t
  simp_all [(scalar_hasDerivAt ..).deriv, Wave.vector, normalResidual, coefficient, inner_smul_right]
  ring

end EulerPacketPrimaryPressure

namespace EulerPacketPrimaryFactorization
open EulerFixedEndpointClassical

variable (ξ)

omit [CompleteSpace U] in
theorem canonicalNormal_equation  t  x :
    HasDerivWithinAt (fun s ↦ D.normal (D.clamp s) x)
      (-(D.M t x).adjoint (D.normal t x)) (EvolutionInterval D.T) t := by
  simpa [extendPath,Data.clamp] using D.normal_hasDerivWithinAt t t.2 x

theorem uncutVelocity_history (t : EvolutionInterval τ) x :
    uncutVelocity B ξ t x = B.coefficients.labelVelocity x ξ t :=
  (physical_homogeneous_unique (G := physicalGenerator (D.initial hTau _) x) _ (fun s ↦ (uncutVelocity_equation B ξ _ x).mono $ Icc_subset_Icc_right htT.le) ⟨0,le_rfl,hTau.le⟩ t (by
      simp [extendPath, uncutVelocity, EulerPacketForwardFactorization.uncutVelocity_initial]
      rfl) fun s ↦
    let C := B.coefficients
    ((C.labelFrame_derivative x s).clm_apply $ velocity_hasDerivWithinAt (hd1 := C.labelFrame_second_derivative x) (hframe := C.labelFrame_equation x) (hTpos := C.time_pos) ..).congr_deriv $ by
    rcases physical_velocity_balance (C.labelFrame x s) (C.labelFrameDerivative x s) _ (HistoryData.normal_ne_zero s x) (Data.frame_tangent _ s x) (Data.frame_range _ s x) (Data.frame_strain ..) _ _ 0 $ by simpa using projected_equation C.lower_pos (C.labelFrame_lower x) (C.labelFrame_derivative x) C.potential_nonneg (C.labelHessian_upper x) C.small ξ s with hb
    simp only [extendPath, inner_zero_right, physicalGenerator_apply, projIcc_val] at *
    linear_combination (norm := module) hb).trans $ by
    unfold extendPath
    erw [projIcc_val]
    rfl
end EulerPacketPrimaryFactorization
variable (D : Data U) (δ : ℝ) (hd0 : 0 < δ) (ξ : U) (hs : tsupport innerCutoff ⊆ D.support)
namespace EulerPacketForwardFactorization
open EulerPacketForwardPrimary EulerSourceNormalResidualBounds
theorem scalar_angle Y (t : EvolutionInterval D.T) x θ :
    deriv (fun s ↦ (forcing D).scalar Y (t,x,s)) θ =
      -(2*⟪D.normal t x,D.M t x (vector D Y (t,x,θ))⟫)/
        ‖D.normal t x‖^2 := by
  dsimp [Forcing.scalar]
  rw [(pointPressure_angle ..).deriv]
  simp [Forcing.vector, residualValue, ← Forcing.raw_eq]
  apply Forcing.mean_zero
  apply Forcing.vam

theorem vector_factorization a (t : EvolutionInterval D.T) x θ :
    vector D (initialData D hd0 (a • ξ) hs) (t,x,θ) =
      (a*profile δ θ) • canonicalVelocity D ξ t x :=
  physical_homogeneous_unique _
    (fun s ↦ (Field.raw_hasDerivWithinAt (Forcing.vectorField_time _ _) s x θ).congr_deriv $ by
      rcases (forcing D).equation (initialData D hd0 (a • ξ) hs) s x θ with hb
      rw [physicalGenerator_apply]
      simp_all [scalar_angle, Data.strain, Data.normalField]
      linear_combination (norm := module) hb) _ t (((Forcing.vectorField _ _).raw_eq ..).trans $ (congrFun (pf_eq (hp := (forcing D).velocityPath_orbit _) (((D.frame _).continuous.comp continuous_fst).clm_apply $ smoothField_continuous _ $ field_smooth δ hd0 _) $ by
      rw [show (forcing D).fullVelocityPath _ ⟨0,le_rfl,D.T_nn⟩ = _ from congrArg (Subtype.val ∘ supportedOperatorMap _ _ _) $ by simp [EulerSourceCylinderEquation.coordinates]; rfl]
      filter_upwards [fullOperatorMap_ae (D.frame _) _, terminal_ae δ hd0 $ a • ξ] with x hm hf
      exact hm.trans $ congrArg _ hf) _).trans $ by simp [uncutVelocity_initial, smul_smul, mul_comm, mul_left_comm]) fun s ↦ (((uncutVelocity_equation ..).const_smul $ innerCutoff x).const_smul $ a*profile δ θ).congr_deriv $ by simp

end EulerPacketForwardFactorization
namespace EulerPacketGeometryLowBounds

def cutoffBound  := 1+(9/rawBump 0)^3

theorem cutoffBound_pos : 0 < cutoffBound := by
  unfold cutoffBound
  positivity [rawBump_pos_zero]

theorem cutoff_le x : innerCutoff x ≤ cutoffBound :=
  le_of_abs_le $ by simpa [majorant, cutoffBound] using le_trans (innerCutoff_gevrey 0 x) $ le_add_of_nonneg_left zero_le_one

end EulerPacketGeometryLowBounds

namespace EulerPacketFirstPressureSign
open EulerPacketGeometryLowBounds

def firstRatio  := 4*cutoffBound

theorem firstRatio_pos : 0 < firstRatio := mul_pos four_pos cutoffBound_pos

def firstSignRate (CM CH : ℝ)  := 4*(3*CM^2+CH)

end EulerPacketFirstPressureSign

-- Keep the tail as a single term when callers infer the coefficients of the residual.
attribute [irreducible] EulerPacketCylinderField.ProfileRegularity.tailSumField
