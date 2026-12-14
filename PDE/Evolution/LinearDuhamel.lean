import PDE.Evolution.ContinuousPath
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Linear evolution operators and Duhamel formulas

Fundamental solutions of linear operator ODEs, Duhamel formulas with Gevrey bounds, evolution
determinants, variational operators, moving normal projections, endpoint Green identities and
strong estimates for the associated two-point problems.
-/

open AddMonoidHomClass ContDiff Continuous ContinuousLinearMap EulerGevrey EulerOperatorGevreyCalculus EulerTransverseGramInverse EulerVolterraConvolution HasDerivAt HasDerivWithinAt Module Set intervalIntegral

set_option maxSynthPendingDepth 5
variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
noncomputable section

open EulerContinuousTimeIntegral EulerFinitePathTensor

-- Merged_LinearFundamentalPath
namespace EulerLinearFundamentalExistence

open EulerPacketExistence AddMonoidHom LipschitzWith

variable {A} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (T) (hT : 0 ≤ T) (B : IccPath T A)

structure FundamentalPath where
  forward : IccPath T A
  backward : IccPath T A
  forward_initial : forward ⟨0,le_rfl,hT⟩ = 1
  forward_backward : ∀ t, forward t * backward t = 1
  backward_forward : ∀ t, backward t * forward t = 1
  derivative : ∀ t : EvolutionInterval T,
    HasDerivWithinAt (extendPath hT forward) (B t * forward t) (EvolutionInterval T) t

variable {T} in
def fundamentalPath : FundamentalPath T hT B :=
  Classical.choice $
    have hb := extendPath_continuous ..
    have hLipL t := lipschitz_of_bound (mulLeft $ extendPath hT B t) ‖B‖ fun x ↦ norm_mul_le_of_le (extendPath_norm_le ..) le_rfl
    have hLipR t := lipschitz_of_bound (-mulRight (extendPath hT B t)) ‖B‖ fun x ↦ by simpa [mul_comm ‖B‖] using norm_mul_le_of_le le_rfl $ extendPath_norm_le ..
    let ⟨Φ, hF0, hF⟩ := exists_global_solution ((hb.comp continuous_fst).mul continuous_snd) hLipL 1
    let ⟨Ψ, hP0, hP⟩ := exists_global_solution (neg $ mul continuous_snd $ hb.comp continuous_fst) hLipR 1
    ⟨⟨⟨_, (HasDerivAt.continuousOn fun t _ ↦ hF t).domRestrict⟩, ⟨_, (HasDerivAt.continuousOn fun t _ ↦ hP t).domRestrict⟩, hF0,
      fun t ↦ congrFun (ODE_solution_unique_univ (fun t ↦ (add (hLipL t) $ hLipR t).lipschitzOnWith) (fun t ↦ ⟨congr_deriv (mul (hF t) $ hP t) $ by simp [mul_assoc], mem_univ _⟩)
        (fun t ↦ ⟨congr_deriv (hasDerivAt_const _ _) $ by simp, mem_univ _⟩) (t₀ := 0) $ by simp [*]) t,
      fun t ↦ (deriv_zero_const T (fun s _ ↦ (mul (hP s) $ hF s).hasDerivWithinAt.congr_deriv $ by simp [mul_assoc]) t).trans $ by simp [*],
      fun t ↦ congr_deriv ((hF t).hasDerivWithinAt.congr_of_mem (fun _ ↦ IccExtend_of_mem hT _) t.2) $ by simp [extendPath]⟩⟩

end EulerLinearFundamentalExistence

-- Merged_LinearDuhamelGevrey
namespace EulerLinearDuhamel
open EulerContinuousTimeWeight EulerContinuousPathCalculus EulerParameterWordGevrey EulerLinearFundamentalExistence FundamentalPath

variable [CompleteSpace E]

section
variable (T) (hT) (B : IccPath T (CLEnd E))

structure Evolution where
  forward : IccPath T (CLEnd E)
  backward : IccPath T (CLEnd E)
  forward_backward : ∀ t, (forward t).comp (backward t) = ContinuousLinearMap.id ℝ E
  backward_forward : ∀ t, (backward t).comp (forward t) = ContinuousLinearMap.id ℝ E
  derivative : ∀ t : EvolutionInterval T, HasDerivWithinAt (extendPath hT forward) ((B t).comp $ forward t) (EvolutionInterval T) t

/-- A homogeneous evolution constructed for an arbitrary continuous operator coefficient. -/
def constructedEvolution : Evolution T hT B :=
  ⟨_, _, forward_backward $ fundamentalPath .., backward_forward $ fundamentalPath .., derivative $ fundamentalPath ..⟩

/-- Its forward path starts at the identity. -/
theorem constructedEvolution_initial :
    (constructedEvolution T hT B).forward ⟨0,le_rfl,hT⟩ = ContinuousLinearMap.id ℝ E :=
  forward_initial _

def volterraOperator : CLEnd (IccPath T E) :=
  ContinuousLinearMap.id ℝ _ - (integral T hT).comp (multiplier B)

namespace Evolution
variable {T hT B} (U : Evolution T hT B)

theorem backward_derivative  t :
    HasDerivWithinAt (extendPath hT U.backward) (-((backward U t).comp $ B t)) (EvolutionInterval T) t :=
  congr_deriv (congr_of_mem ((hasFDerivAt_ringInverse (𝕜 := ℝ) ⟨_, _, forward_backward U _, backward_forward U _⟩).comp_hasDerivWithinAt _ $ derivative U t) (fun s _ ↦ (Ring.inverse_unit ⟨_, _, forward_backward U _, backward_forward U _⟩).symm) t.2) $ by simp [mul_def, comp_assoc, forward_backward]

def propagator (t s : EvolutionInterval T) := (forward U t).comp $ backward U s

variable (f) (a0)
def solutionReal t :=
  extendPath hT U.forward t (backward U ⟨0, le_rfl, hT⟩ a0 + ∫ s in 0..t, extendPath hT U.backward s (extendPath hT f s))

def solution : IccPath T E :=
  ⟨fun t ↦ solutionReal U f a0 t, (clm_apply (extendPath_continuous ..)
    $ add continuous_const (differentiable_integral_of_continuous $ clm_apply (extendPath_continuous ..) $ extendPath_continuous ..).continuous).comp continuous_subtype_val⟩

theorem solution_apply t : solution U f a0 t = solutionReal U f a0 t := rfl

@[simp] theorem solution_initial : solution U f a0 ⟨0, le_rfl, hT⟩ = a0 := by
  simp [solution, solutionReal, extendPath, ← comp_apply, forward_backward]

theorem solutionReal_zero : solutionReal U f a0 0 = a0 := solution_initial ..

theorem solution_derivative  t :
    HasDerivWithinAt (solutionReal U f a0) (B t (solution U f a0 t) + f t) (EvolutionInterval T) t :=
  congr_deriv (clm_apply (derivative U t) ((realIntegral_hasDerivAt T hT (multiplier U.backward f) t).const_add _).hasDerivWithinAt) $ by
    simp [solution_apply, solutionReal, extendPath, ← comp_apply, forward_backward, comp_assoc]

theorem solution_unique (a : ℝ → E)
    (ha : ∀ t, HasDerivWithinAt a (B t (a t) + f t) (EvolutionInterval T) t) (h0 : a 0 = a0) (t : EvolutionInterval T) :
    a t = solutionReal U f a0 t := by
  simpa [extendPath, h0, solutionReal_zero, sub_eq_zero, ← comp_apply, forward_backward] using congrArg (forward U t) $ deriv_zero_const T (Subtype.forall.1 fun s ↦ congr_deriv (clm_apply (backward_derivative U s) $ sub (ha s) $ solution_derivative U f a0 s) $ by simp [extendPath, solution_apply]) t

def forcingOperator : CLEnd (IccPath T E) :=
  (multiplier U.forward).comp $ (integral T hT).comp $ multiplier U.backward

def initialOperator : CLM E (IccPath T E) :=
  (multiplier U.forward).comp $ (const ℝ _).comp $ backward U ⟨0, le_rfl, hT⟩

theorem solution_eq_operators : solution U f a0 = initialOperator U a0 + forcingOperator U f := by
  ext t
  simp [initialOperator, forcingOperator, realIntegral, solution, solutionReal, extendPath]

theorem solution_integral :
    solution U f a0 = (const ℝ $ EvolutionInterval T) a0 + integral T hT (multiplier B (solution U f a0) + f) := by
  ext t
  simpa [solution_apply, solutionReal_zero] using eq_initial_add_integral T hT (multiplier B _ + f) _ (solution_derivative U f a0) t

include U in
theorem volterraOperator_injective : Function.Injective $ volterraOperator T hT B := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have he : w = integral T hT (multiplier B w) := sub_eq_zero.1 hw
  ext t
  simpa [extendPath, solutionReal] using solution_unique U 0 0 (extendPath hT w) (by simpa [extendPath, ← he] using integral_hasDerivWithinAt T hT $ multiplier B w) (by rw [he]; simp [extendPath, realIntegral]) t

theorem volterra_op_inv h :
    volterraOperator T hT B ((1 + forcingOperator U ∘L multiplier B) h) = h := by
  have := solution_integral U (multiplier B h) 0
  simp [volterraOperator, solution_eq_operators] at this ⊢
  grind

def volterraEquiv : IccPath T E ≃L[ℝ] IccPath T E :=
  ContinuousLinearEquiv.equivOfInverse _
    (ContinuousLinearMap.id ℝ _ + U.forcingOperator.comp _)
    (fun _ ↦ volterraOperator_injective U $ volterra_op_inv U _) U.volterra_op_inv

def weightedSolution (g : IccPath T ℝ) (hg : ∀ t, 0 < g t) (f : IccPath T E) (a0 : E) : IccPath T E :=
  normalize g hg $ solution U (weight g f) a0

end Evolution
end
open Evolution

def frozenAmplitude (T C CB : ℝ) := 1 + 2 * C * T * CB

variable (ι) [Fintype ι] (q)
def forwardSobolevAmplitude (T C CB Rc : ℝ) :=
  sobolevCoefficientAmplitude ι q Rc $ frozenAmplitude T C CB

def forwardSobolevCost (T C A D CB Rc : ℝ) :=
  1 + sobolevInverseCost 1 (forwardSobolevAmplitude ι q T C CB Rc) q *
    (forwardSobolevAmplitude ι q T C CB Rc + C * A + C * T * D)

theorem weightedSolution_contDiff {P} [NormedAddCommGroup P] [NormedSpace ℝ P]  T hT B {U : ∀ x, Evolution T hT $ B x}  g hg  f {a0 : P → E} {n} (hB : ContDiff ℝ n B) (hf : ContDiff ℝ n f) (ha0 : ContDiff ℝ n a0) :
    ContDiff ℝ n fun x ↦ weightedSolution (U x) g hg (f x) $ a0 x := by
  have hv : ContDiff ℝ n fun x ↦ inverse (volterraOperator T hT $ B x) := contDiff_iff_contDiffAt.2 fun x ↦ by
    exact (contDiffAt_map_inverse (U x).volterraEquiv).comp x (sub contDiff_const $ clm_comp contDiff_const $ contDiff_multiplier hB).contDiffAt
  unfold weightedSolution
  convert clm_apply contDiff_const $ clm_apply hv $ ((const ℝ _).coprod $ integral T hT ∘L weight g).contDiff.comp $ prodMk ha0 hf using 3 with x
  erw [inverse_equiv (U x).volterraEquiv, ContinuousLinearEquiv.eq_symm_apply]
  simp [volterraEquiv, volterraOperator]
  grind [solution_integral]

open ContinuousMap in
theorem weightedSolution_block_gevrey_at {P E ι} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Fintype ι] (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) q T hT B {U : ∀ x, Evolution T hT $ B x} g hg f {a0 : P → E}
    (hB : ContDiff ℝ ∞ B) (hf : ContDiff ℝ ∞ f) (ha0 : ContDiff ℝ ∞ a0) (hg0 : g ⟨0, le_rfl, hT⟩ = 1)
    {C A D CB Rc R} (hC : 0 ≤ C) (hA : 0 ≤ A) (hD : 0 ≤ D) (hCB : 0 ≤ CB) (hRc : 0 ≤ Rc)
    (hR : 2 * forwardSobolevCost ι q T C A D CB Rc * (sobolevCoefficientRadius ι Rc + 1) ≤ R)
    (hBb : ∀ n y, ‖iteratedFDeriv ℝ n B y‖ ≤ CB * majorant Rc 0 n)
    {x} (hU : ∀ t s, s ≤ t → ‖propagator (U x) t s‖ ≤ C * g t / g s)
    d (hforce : ∀ n, block directions q f n x ≤ D * majorant R d n)
    (hinitial : ∀ n, block directions q a0 n x ≤ A * majorant R d n) n :
    block directions q (fun y ↦ weightedSolution (U y) g hg (f y) $ a0 y) n x ≤ majorant R (d + 1) n := by
  let K := normalize g hg ∘L (U x).forcingOperator ∘L weight g
  have hfrozen : 0 ≤ frozenAmplitude T C CB := by
    unfold frozenAmplitude
    positivity
  have hCF := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc _ hRc hfrozen
  have hP t s (h : s ≤ t) v : ‖(g t)⁻¹ • propagator (U x) t s (g s • v)‖ ≤ C * norm v := by
    have := hg s
    have := hg t
    simp [norm_smul, abs_of_pos, *]
    grw [le_opNorm, hU t s h]
    field_simp
    rfl
  have hK_bd : norm K ≤ C * T := opNorm_le_bound _ (by positivity) fun φ ↦ (norm_le _ $ by positivity).2 fun t ↦ by
    simp [K]
    erw [← intervalIntegral_comp_comm _ ?_, ← integral_smul]
    refine le_trans (norm_integral_le_of_norm_le_const fun s hs ↦ le_trans (hP t _ ?_ $ φ _) $ by grw [φ.norm_coe_le_norm]) ?_
    simpa [t.2.1] using monotone_projIcc hT hs.2
    grw [abs_sub_le_of_nonneg_of_le t.2.1 t.2.2 le_rfl hT]
    linarith
    apply intervalIntegrable
    apply extendPath_continuous
  have hc := sub hB $ contDiff_const (c := B x)
  have hm := contDiff_multiplier hc
  have hAb : HasDerivativeMajorant (fun y ↦ 1 - K ∘L coefficientMap (B y - B x)) Rc (frozenAmplitude T C CB) 0 := fun j y ↦
    le_trans (sub_bound contDiff_const (clm_comp contDiff_const hm) (const_bound hRc norm_id_le) (linear_bound_of_le (le_trans (norm_compL_apply_le K) hK_bd) hm $ multiplier_bound hc $ sub_bound hB contDiff_const hBb $ const_bound hRc $ by simpa [majorant] using hBb 0 x) j y) $ by
      unfold frozenAmplitude
      linarith
  apply block_inverse_gevrey_at directions q _ _ _ _ _ _ _
    x _ 1 (C * (A + T * D)) R _ _ _ (sobolevCoefficientRadius_nonneg Rc hRc) hR norm_id_le (baseSize_of_tensor_bound hd (by fun_prop) hRc hfrozen hAb x) (coefficientBlock_of_tensor_bound hd (by fun_prop) hRc hfrozen hAb ·.succ x) d fun j ↦ le_trans (block_linear_pair_le directions q (coprod ((normalize g hg).comp (U x).initialOperator) K) C _ (fun p r ↦ norm_add_le_of_le ((norm_le _ $ by positivity).2 fun t ↦ by simpa [hg0, initialOperator, propagator] using hP t ⟨0, le_rfl, hT⟩ t.2.1 p) $ le_of_opNorm_le K hK_bd r) _ _ ha0 hf ..) $ by grw [hinitial, hforce]; linarith
  fun_prop
  solve_by_elim [weightedSolution_contDiff]
  fun_prop
  intro y
  simp [weightedSolution]
  set S := solution _ _ $ a0 y
  have := show S = solution (U x) (weight g $ _ + multiplier (B y - B x) (normalize g hg S)) _ from ext $ solution_unique _ _ _ _ (fun s ↦ congr_deriv (solution_derivative _ ..) $ by simp [S, solution_apply, hg, ne_of_gt]; abel) (solution_initial ..)
  grind [solution_eq_operators]
  simp [-coefficientMap_apply]
  all_goals
    unfold forwardSobolevCost forwardSobolevAmplitude
    nlinarith [mul_nonneg hC $ add_nonneg hA $ mul_nonneg hT hD, sobolevInverseCost_nonneg 1 _ zero_le_one hCF q]

namespace Evolution
variable [CompleteSpace F] {T hT B D} (U : Evolution T hT B) (V : Evolution T hT D) (L : CLM E F) (hL : ∀ t u, D t (L u) = L (B t u))
include hL

theorem solution_map f a0 :
    solution V (L.compLeftContinuous ℝ (EvolutionInterval T) f) (L a0) = L.compLeftContinuous ℝ (EvolutionInterval T) (solution U f a0) := by
  ext t
  symm
  exact solution_unique V _ _ _ (fun s ↦ congr_deriv (L.hasFDerivAt.comp_hasDerivWithinAt _ $ solution_derivative U ..) $ by rw [map_add, ← hL]; rfl) (congrArg L $ solution_initial ..) t

end Evolution
end EulerLinearDuhamel

-- Merged_LinearEvolutionDeterminant

/-! Jacobi's formula in every finite dimension, and determinant preservation
for the actual linear evolution with trace-free coefficient. -/

open scoped RealInnerProductSpace
open EulerCoerciveProjection EulerInitialTimePrimitive EulerMeanSolenoidal EulerSmoothLimit EulerTerminalTimePrimitive EulerTimeH1FieldProduct EulerTimeH1OperatorProduct EulerTimeLp EulerTimeWeakDerivative EulerTransverseGramPath EulerTransverseStrongAlgebra EulerTransverseVariationalInverse InnerProductSpace MeasureTheory EulerHilbertCoerciveTransport EulerLiftedPressure EulerTransverseFrameCoordinates

namespace EulerTimeH1PointwiseBounds

theorem eq_primitive_add_terminal {E}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T} (hT : 0 ≤ T) {g} {η : ℝ → E}
    (hy : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (g t) t) t (ht : t ∈ EvolutionInterval T) :
    η t = realPrimitive T g t + η T :=
  eq_add_of_sub_eq $ eq_realPrimitive_of_ac_hasDerivAt_ae T hT g _
    (hy.sub contDiffOn_const.absolutelyContinuousOnInterval)
    (hder.mono fun _ h ↦ h.sub_const _) (sub_self _) t ht
end EulerTimeH1PointwiseBounds

-- Merged_MeanVariationalOperator
namespace EulerMeanVariationalOperator

/-!
# The mean displacement form with its initial boundary operator

The operator is constructed as `I - J* H J + R* C R`, where `J` is the
actual displacement primitive and `R` its initial trace.  The boundary lower
bound is required only on the trace image, as in the source's solenoidal space.
-/

variable {V X : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (J : CLM V W) (R : CLM V X) (H : CLEnd W) (C : CLEnd X)
/-- The actual bounded operator representing kinetic, potential, and boundary terms. -/
def meanOperator  :=
  dirichletOperator J H + R.adjoint.comp (C.comp R)

/-- The constructed operator has exactly the intended bilinear form. -/
theorem meanOperator_inner u v :
    ⟪meanOperator J R H C u, v⟫ =
      ⟪u, v⟫-⟪H (J u), J v⟫+⟪C (R u), R v⟫ := by
  simp [meanOperator, dirichletOperator, inner_add_left, inner_sub_left, adjoint_inner_left]

end EulerMeanVariationalOperator

-- Merged_MovingNormalProjection
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : E)
namespace EulerMovingNormalProjection

/-!
The actual orthogonal projection onto a moving ray's perpendicular plane.
The derivative bound depends on the ray equation through `‖m'‖/‖m‖`, and
therefore costs only the parent matrix norm, with no deformation-gradient loss.
-/

def normalProjection  := ((ℝ ∙ m)ᗮ).starProjection

theorem normalProjection_formula :
    normalProjection m = ContinuousLinearMap.id ℝ E - (norm m ^ 2)⁻¹ • rankOne ℝ m m := by
  ext
  simp [normalProjection, Submodule.starProjection_singleton, div_eq_inv_mul, smul_smul]

def normalProjectionDerivative (m m1 : E)  :=
  -((- (2 * inner ℝ m m1) / (norm m ^ 2) ^ 2) • rankOne ℝ m m +
    (norm m ^ 2)⁻¹ • (rankOne ℝ m1 m + rankOne ℝ m m1))

end EulerMovingNormalProjection

-- Merged_TransverseEndpointGreen
variable [CompleteSpace E] (T) (hT) (H : IccPath T (CLEnd E))
namespace EulerTransverseEndpointEnergy
variable {T} in
def energyOperator  :=
  dirichletOperator (initialPrimitiveTimeLp hT) $ timeMultiplier hT H

theorem energyOperator_inner u v :
    ⟪energyOperator hT H u, v⟫ = inner ℝ u v -
      ⟪timeMultiplier hT H (initialPrimitiveTimeLp hT u),
        initialPrimitiveTimeLp hT v⟫ := by
  simp [energyOperator, dirichletOperator, inner_sub_left, adjoint_inner_left]

theorem energyOperator_coercive K (hK : 0 ≤ K)
    (hH : ∀ t x, ⟪H t x, x⟫ ≤ K * norm x ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2) u :
    1 / 2 * ‖u‖ ^ 2 ≤ ⟪energyOperator hT H u, u⟫ := by
  rw [energyOperator_inner, real_inner_self_eq_norm_sq]
  nlinarith [timeMultiplier_quadratic_upper T hT H K hH $ initialPrimitiveTimeLp hT u, initialPrimitiveTimeLp_norm_sq_le T hT u]

end EulerTransverseEndpointEnergy
end

variable {U E V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T) (hT) (Q Q1 Q2 : IccPath T (CLM U E)) (H : IccPath T (CLEnd E)) (c) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2) (hd : IccPath.HasDerivative hT Q Q1) (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫ ≤ K * norm x ^ 2) (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

-- Merged_MeanCoefficientMultipliers
namespace EulerMeanCoefficients

/-! Continuous matrix fields act as genuine bounded operators on ordinary R³ L². -/

abbrev Field := BoundedContinuousFunction Space $ CLEnd Space

/-- Uniform coefficient convergence implies operator-norm convergence by this CLM. -/
def multiplier : CLM Field (CLEnd L2) :=
  LinearMap.mkContinuous ⟨⟨fun A : Field ↦ coefficientOperator (A := A) (by fun_prop) A.norm_coe_le_norm, by measurability⟩, by measurability⟩ 1 fun A ↦ by simpa using coefficientOperator_norm_le ..

variable (A B : Field)
theorem multiplier_ae u :
    multiplier A u =ᵐ[volume] fun x ↦ A x $ u x :=
  coefficientOperator_ae ..

theorem multiplier_adjoint (hB : ∀ x, B x = adjoint (A x)) :
    multiplier B = adjoint (multiplier A) :=
  (eq_adjoint_iff ..).2 fun u v ↦ integral_congr_ae $ by
    filter_upwards [multiplier_ae B u, multiplier_ae A v] with x hb ha
    simp_all [adjoint_inner_left]

-- Merged_MeanCoefficientTime

def operatorPath : CLM C(Icc 0 T, Field) C(Icc 0 T, CLEnd L2) :=
  multiplier.compLeftContinuous ℝ _

open BoundedContinuousFunction in
theorem operatorPath_hasDerivWithinAt {A A' : IccPath T Field} (hpoint : IccPath.HasPointwiseDerivative hT A A') :
    ∀ t,
      HasDerivWithinAt (extendPath hT $ operatorPath T A) (operatorPath T A' t)
        (Icc 0 T) t := fun t ↦ multiplier.hasFDerivAt.comp_hasDerivWithinAt _ $ (((realIntegral_hasDerivAt ..).const_add _).hasDerivWithinAt.congr_of_mem (fun s hs ↦ ext fun x ↦ (eq_initial_add_integral T hT ⟨evalCLM ℝ x ∘ A', by fun_prop⟩ (extendPath hT A · x) (fun r ↦ by simpa [extendPath] using hpoint r r.2 x) ⟨s, hs⟩).trans $ congrArg _ $ intervalIntegral_comp_comm _ $ (extendPath_continuous ..).intervalIntegrable 0 s) t.2).congr_deriv $ IccExtend_val ..

end EulerMeanCoefficients

-- Merged_TransverseStrongEstimates

namespace EulerMeanVariationalInverse

variable (FInv F F' : IccPath T (CLEnd L2))
variable {T} in
def solenoidalFrame : IccPath T (CLM solenoidalSpace L2) :=
  ⟨fun t ↦ (F t).comp solenoidalSpace.subtypeL, by fun_prop⟩

variable {T F F'} in
theorem solenoidalFrame_hasDerivWithinAt
    (hF : IccPath.HasDerivative hT F F') :
    ∀ t, HasDerivWithinAt (extendPath hT $ solenoidalFrame F) (solenoidalFrame F' t) (EvolutionInterval T) t := by
  intro t
  have := (hF t).clm_comp $ hasDerivWithinAt_const _ _ solenoidalSpace.subtypeL
  simpa

def meanFrameCoercivity  := ((norm FInv + 1) ^ 2)⁻¹

theorem meanFrameCoercivity_pos : 0 < meanFrameCoercivity T FInv := by
  unfold meanFrameCoercivity
  positivity

theorem solenoidalFrame_lower
    (hInv : ∀ t x, FInv t (F t x) = x) t z :
    meanFrameCoercivity T FInv * ‖z‖ ^ 2 ≤ ‖solenoidalFrame F t z‖ ^ 2 := by
  rw [meanFrameCoercivity, inv_mul_le_iff₀ $ by positivity, ← mul_pow]
  gcongr
  apply le_trans $ hInv t z ▸ (FInv t).le_opNorm _
  gcongr
  linarith [FInv.norm_coe_le_norm t]
  rfl

end EulerMeanVariationalInverse
variable (u : TimeLp T E)

namespace EulerTransverseMomentumRegularity
def momentum  := (timeMultiplier hT Q).adjoint u

def momentumForcing f  :=
  (timeMultiplier hT Q1).adjoint u -
    (timeMultiplier hT Q).adjoint
      (timeMultiplier hT H $ primitiveTimeLp hT u) +
    (timeMultiplier hT Q).adjoint f

theorem momentum_ae :
    momentum T hT Q u =ᵐ[timeMeasure T]
      fun t ↦ (extendPath hT Q t).adjoint $ u t := by
  rw [momentum, timeMultiplier_adjoint]
  apply timeMultiplier_ae

end EulerTransverseMomentumRegularity
namespace EulerTransverseEndpointMomentum
def initialMomentumForcing  :=
  (timeMultiplier hT Q1).adjoint -
    (timeMultiplier hT Q).adjoint.comp
      ((timeMultiplier hT H).comp $ initialPrimitiveTimeLp hT)

variable {T}
def momentumPath t  :=
  realPrimitive T (initialMomentumForcing T hT Q Q1 H u) t +
    (((-T)⁻¹ • (initialTrace hT).comp
      ((timeMultiplier hT Q).adjoint -
        (primitiveTimeLp hT).comp (initialMomentumForcing T hT Q Q1 H))) u)
end EulerTransverseEndpointMomentum
namespace EulerTransverseForwardInverse
def generator : IccPath T (CLEnd U) :=
  ⟨fun t ↦ (-2 : ℝ) • (gramInversePath hc hQ t).comp ((Q t).adjoint.comp $ Q1 t),
    by fun_prop⟩
end EulerTransverseForwardInverse

namespace EulerTransverseInitialCoordinates
variable {T} in
def initialCoordinates t  :=
  extendPath hT (frameLeftInversePath Q c hc hQ) t $ initialRealPrimitive T u t

def initialCoordinateDerivative  :=
  fieldProductDerivative hT (frameLeftInversePath Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q1 c hc hQ) (initialPrimitiveTimeLp hT u) u

theorem initialCoordinates_reconstruct
    (huRange : ∀ t, ∃ x, Q t x = initialRealPrimitive T u t)
    t :
    Q t (initialCoordinates hT Q c hc hQ u t) = initialRealPrimitive T u t := by
  rcases huRange t with ⟨x, hx⟩
  erw [initialCoordinates, extendPath, projIcc_val, ← hx, frameLeftInverse_apply]
  bound

include hd
theorem initialCoordinates_h1 :
    AbsolutelyContinuousOnInterval (initialCoordinates hT Q c hc hQ u) 0 T ∧
      timeMultiplier hT (frameLeftInversePath Q c hc hQ) (initialPrimitiveTimeLp hT u) =ᵐ[timeMeasure T]
        initialCoordinates hT Q c hc hQ u ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt (initialCoordinates hT Q c hc hQ u)
          (initialCoordinateDerivative T hT Q Q1 c hc hQ u t) t :=
  by
  apply fieldProduct_h1 (hA := frameLeftInversePath_hasDerivWithinAt T Q _ c hc hQ hT hd)
  apply initialRealPrimitive_absolutelyContinuous
  apply initialPrimitiveTimeLp_ae
  apply initialRealPrimitive_hasDerivAt_ae

theorem initialCoordinateDerivative_reconstruct_ae {u}
    (huRange : ∀ t, ∃ x, Q t x = initialRealPrimitive T u t) :
    ∀ᵐ t ∂timeMeasure T,
      u t = extendPath hT Q1 t (initialCoordinates hT Q c hc hQ u t) +
        extendPath hT Q t (initialCoordinateDerivative T hT Q Q1 c hc hQ u t) := by
  filter_upwards [ae_Ioo T, initialRealPrimitive_hasDerivAt_ae T u,
    (initialCoordinates_h1 T hT Q _ c hc hQ hd u).2.2, operatorPath_hasDerivAt_ae T hT Q _ hd] with t ht hu hv hQt
  exact (hu.congr_of_eventuallyEq $ by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    simpa [extendPath, projIcc_of_mem hT hs] using initialCoordinates_reconstruct T hT Q c hc hQ u huRange ⟨s,hs⟩).unique $ hQt.clm_apply hv
end EulerTransverseInitialCoordinates
namespace EulerTransverseCoordinateRegularity
def coordinateDerivative  :=
  productDerivative hT (frameLeftInversePath Q c hc hQ)
    (frameLeftInverseDerivativePath T Q Q1 c hc hQ) u

include hd

theorem coordDeriv_prodDeriv v :
    coordinateDerivative T hT Q Q1 c hc hQ (productDerivative hT Q Q1 v) = v :=
  by
  apply terminalPrimitive_injective
  ext t
  erw [terminalPrimitive_productDerivative T hT _ _ $ frameLeftInversePath_hasDerivWithinAt T Q _ c hc hQ hT hd, terminalPrimitive_productDerivative T hT Q _ hd, frameLeftInverse_apply]
  bound
end EulerTransverseCoordinateRegularity
open EulerTransverseCoordinateRegularity EulerTransverseMomentumRegularity EulerTransverseEndpointMomentum EulerTransverseInitialCoordinates EulerMeanVariationalOperator EulerTransverseEndpointEnergy
namespace EulerTransverseEndpointVelocity
variable (H : IccPath T (CLEnd E)) (u : TimeLp T E)

def coordinateVelocityPath (t : ℝ)  :=
  extendPath hT (gramInversePath hc hQ) t
    $ momentumPath hT Q Q1 H u t -
      extendPath hT (mixedPath Q Q1) t (initialCoordinates hT Q c hc hQ u t)

def physicalVelocityPath (t : ℝ)  :=
  extendPath hT Q1 t (initialCoordinates hT Q c hc hQ u t) +
    extendPath hT Q t (coordinateVelocityPath T hT Q Q1 c hc hQ H u t)

end EulerTransverseEndpointVelocity
namespace EulerTransverseStrongEquation

def coordinateSecondDerivative H u f  :=
  let v := coordinateDerivative T hT Q Q1 c hc hQ u
  let ξ := primitiveTimeLp hT v
  fieldProductDerivative hT (gramInversePath hc hQ) (gramInverseDerivativePath T Q Q1 c hc hQ)
    (momentum T hT Q u - timeMultiplier hT (mixedPath Q Q1) ξ)
    $ momentumForcing T hT Q Q1 H u f - fieldProductDerivative hT (mixedPath Q Q1) (mixedDerivativePath T Q Q1 Q2) ξ v

end EulerTransverseStrongEquation

namespace EulerTransverseStrongEstimates

theorem frameLeftInversePath_norm : ‖frameLeftInversePath Q c hc hQ‖ ≤ c⁻¹ * norm Q :=
  (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ le_trans (opNorm_comp_le _ _) $ by
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact gramInverse_norm hc $ hQ t
    exact Q.norm_coe_le_norm t

theorem frameLeftInverseDerivativePath_norm : ‖frameLeftInverseDerivativePath T Q Q1 c hc hQ‖ ≤ 2 * c⁻¹ ^ 2 * norm Q ^ 2 * norm Q1 + c⁻¹ * norm Q1 :=
  (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ by
    have hi := gramInverse_norm hc $ hQ t
    simp only [frameLeftInverseDerivativePath, gramInverseDerivativePath, gramDerivativePath, gramInversePath, ContinuousMap.coe_mk]
    grw [norm_add_le, opNorm_comp_le, norm_neg, opNorm_comp_le, opNorm_comp_le, norm_add_le, opNorm_comp_le, opNorm_comp_le, opNorm_comp_le]
    simp only [LinearIsometryEquiv.norm_map]
    grw [hi, hi, Q.norm_coe_le_norm t, Q.norm_coe_le_norm t, Q1.norm_coe_le_norm t]
    linarith

end EulerTransverseStrongEstimates
open EulerTransverseStrongEstimates EulerTransverseStrongEquation

namespace EulerContinuousGramAcceleration

def accelerationPath v f  :=
  multiplier (gramInversePath hc hQ)
    $ multiplier (adjointPath T Q) $ f - (2 : ℝ) • multiplier Q1 v

end EulerContinuousGramAcceleration

namespace EulerTimeH1FrameTransport

variable {T} in
def transportCost  :=
  1 + ((2 * c⁻¹ ^ 2 * norm Q ^ 2 * norm Q1 + c⁻¹ * norm Q1) * T + c⁻¹ * norm Q)

include hc hQ hd in
theorem prodDeriv_sq_lower v :
    (transportCost Q Q1 c)⁻¹ ^ 2 * ‖v‖ ^ 2 ≤ ‖productDerivative hT Q Q1 v‖ ^ 2 := by
  unfold transportCost
  rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← mul_pow]
  gcongr
  nth_rw 1 [← coordDeriv_prodDeriv T hT Q _ c hc hQ hd v]
  grw [coordinateDerivative, productDerivative, add_apply, comp_apply, norm_add_le, timeMultiplier_apply_le, timeMultiplier_apply_le, le_of_opNorm_le _ $ EulerTimeLpCoefficientGevrey.primitive_norm_le_time .., frameLeftInverseDerivativePath_norm, frameLeftInversePath_norm]
  nlinarith [norm_nonneg $ productDerivative hT Q Q1 v]
variable {T} in
def zeroTraceDerivatives : Submodule ℝ $ TimeLp T U := LinearMap.ker (initialTrace hT).toLinearMap

instance zeroTraceDerivatives_complete T hT : CompleteSpace $ zeroTraceDerivatives (U := U) (T := T) hT :=
  (initialTrace ..).isClosed_ker.completeSpace_coe

end EulerTimeH1FrameTransport
open EulerTimeH1FrameTransport

namespace EulerTransverseFixedSpaceInverse

variable {T} in
def fixedFrameDerivative  :=
  (productDerivative hT Q Q1).comp (zeroTraceDerivatives hT).subtypeL

variable {T} in
def fixedFramePrimitive  :=
  (primitiveTimeLp hT).comp $ fixedFrameDerivative hT Q Q1

section
variable (D : CLM W (TimeLp T E)) (Φ : CLEnd (TimeLp T E)) (c0) (hc0 : 0 < c0) (hD : ∀ v, c0 * ‖v‖ ^ 2 ≤ ‖D v‖ ^ 2) (hPhi : ∀ v, ‖D v‖ ^ 2 / 2 ≤ ⟪Φ (D v), D v⟫)
include hD hPhi
/-- The one fixed-space time-variational solver for the operator `D* Φ D` on any closed space `W`. -/
theorem fixedOperator_coercive v : c0 / 2 * ‖v‖ ^ 2 ≤ ⟪transportedOperator D Φ v, v⟫ := by
  rw [transportedOperator_inner]
  grind

def fixedSolver  :=
  (coerciveInverse _ (half_pos hc0) $ fixedOperator_coercive T D Φ c0 hD hPhi).comp $ -((primitiveTimeLp hT).comp D).adjoint

theorem fixedSolver_weak f v :
    ⟪transportedOperator D Φ (fixedSolver T hT D Φ c0 hc0 hD hPhi f), v⟫ = -⟪f, primitiveTimeLp hT $ D v⟫ := by
  simp [fixedSolver, adjoint_inner_left]

end

def fixedFrameOperator :=
  transportedOperator (fixedFrameDerivative hT Q Q1) $ dirichletOperator (primitiveTimeLp hT) $ timeMultiplier hT H

theorem fixedFrameOperator_inner u v :
    ⟪fixedFrameOperator T hT Q Q1 H u, v⟫ = ⟪fixedFrameDerivative hT Q Q1 u, fixedFrameDerivative hT Q Q1 v⟫ -
      ⟪timeMultiplier hT H (fixedFramePrimitive hT Q Q1 u), fixedFramePrimitive hT Q Q1 v⟫ := by
  rw [fixedFrameOperator, transportedOperator_inner]
  simp [dirichletOperator, inner_sub_left, adjoint_inner_left]
  rfl

def fixedCoercivity  := (transportCost Q Q1 c)⁻¹ ^ 2 / 2

section
omit [CompleteSpace U] [CompleteSpace E]
include hT hc
theorem fixedCoercivity_pos : 0 < fixedCoercivity T Q Q1 c := by
  unfold fixedCoercivity transportCost
  positivity

theorem inv_fixedCoercivity_le {r} (hr : transportCost Q Q1 c ≤ r) :
    (fixedCoercivity T Q Q1 c)⁻¹ ≤ 2*r^2 := by
  simp [fixedCoercivity]
  gcongr
  unfold transportCost
  positivity
end

include hK hH in
theorem robin_form (B0 : CLEnd E) B (hB : 0 ≤ B) (hs : K * (T ^ 2 / 2) + B * T ≤ 1 / 2) {u} (hu : -B * ‖initialTrace hT u‖ ^ 2 ≤ ⟪B0 (initialTrace hT u), initialTrace hT u⟫) :
    ‖u‖ ^ 2 / 2 ≤ ⟪meanOperator (primitiveTimeLp hT) (initialTrace hT) (timeMultiplier hT H) B0 u, u⟫ := by
  rw [meanOperator_inner, real_inner_self_eq_norm_sq]
  nlinarith [timeMultiplier_quadratic_upper T hT H K hH $ primitiveTimeLp hT u, primitiveTimeLp_norm_sq_le T hT u, show ‖initialTrace hT u‖ ^ 2 ≤ _ from integral_norm_sq_le u hT]

include hc hQ hd K hK hH hsmall
theorem fixedFrameOperator_coercive v :
    fixedCoercivity T Q Q1 c * ‖v‖ ^ 2 ≤ ⟪fixedFrameOperator T hT Q Q1 H v, v⟫ := by
  apply fixedOperator_coercive
  intro
  apply prodDeriv_sq_lower _ _ _ _ _ hc hQ hd
  intro
  simpa [meanOperator] using robin_form T hT H K hK hH 0 0 le_rfl (by linarith) $ by simp

variable {T} in
def fixedFrameSolver  :=
  fixedSolver T hT (fixedFrameDerivative hT Q Q1) _ _ (by
    unfold transportCost
    positivity) (prodDeriv_sq_lower T hT Q Q1 c hc hQ hd ·) fun _ ↦ by simpa [meanOperator] using robin_form T hT H K hK hH 0 0 le_rfl (by linarith) $ by simp

theorem fixedFrameSolver_weak f v :
    let u := fixedFrameSolver hT Q Q1 H c hc hQ hd K hK hH hsmall f
    ⟪fixedFrameDerivative hT Q Q1 u, fixedFrameDerivative hT Q Q1 v⟫ -
      ⟪timeMultiplier hT H (fixedFramePrimitive hT Q Q1 u), fixedFramePrimitive hT Q Q1 v⟫ = -⟪f, fixedFramePrimitive hT Q Q1 v⟫ :=
  by
  simp only [← fixedFrameOperator_inner]
  apply fixedSolver_weak

theorem fixedFrameSolver_unique f u
    (hu : ∀ v, ⟪fixedFrameDerivative hT Q Q1 u, fixedFrameDerivative hT Q Q1 v⟫ -
      ⟪timeMultiplier hT H (fixedFramePrimitive hT Q Q1 u), fixedFramePrimitive hT Q Q1 v⟫ = -⟪f, fixedFramePrimitive hT Q Q1 v⟫) :
    u = fixedFrameSolver hT Q Q1 H c hc hQ hd K hK hH hsmall f :=
  (inverse_operator_apply _ _ (fixedCoercivity_pos _ hT _ _ _ hc) (fixedFrameOperator_coercive _ _ _ _ _ _ hc hQ hd _ hK hH hsmall) u).symm.trans $ congrArg _ $ ext_inner_right ℝ fun v ↦ by
    rw [fixedFrameOperator_inner, hu]
    simp [fixedFramePrimitive, adjoint_inner_left]

end EulerTransverseFixedSpaceInverse
open EulerTransverseFixedSpaceInverse

namespace EulerTransverseFixedStrong

/-- The weak equation tested against zero-trace fields: the common hypothesis of every fixed solver. -/
def Weak w f  :=
  ∀ v ∈ zeroTraceDerivatives hT, ⟪productDerivative hT Q Q1 w, productDerivative hT Q Q1 v⟫ -
    ⟪timeMultiplier hT H (primitiveTimeLp hT $ productDerivative hT Q Q1 w), primitiveTimeLp hT $ productDerivative hT Q Q1 v⟫ =
    -⟪f, primitiveTimeLp hT $ productDerivative hT Q Q1 v⟫

include hd

variable {Q2 : IccPath T (CLM U E)} (hd1 : IccPath.HasDerivative hT Q1 Q2) (hframe : ∀ t, Q2 t = -((H t).comp $ Q t))
include hd1 hframe
open Lp in
theorem strong_of_ac u f w (hw : productDerivative hT Q Q1 w = u)
    p (hpAC : AbsolutelyContinuousOnInterval p 0 T)
    (hp : momentum T hT Q u =ᵐ[timeMeasure T] p)
    (hpder : ∀ᵐ t ∂timeMeasure T, HasDerivAt p (momentumForcing T hT Q Q1 H u f t) t) :
    let vel t := extendPath hT (gramInversePath hc hQ) t $ p t - extendPath hT (mixedPath Q Q1) t (realPrimitive T w t)
    AbsolutelyContinuousOnInterval vel 0 T ∧
      w =ᵐ[timeMeasure T] vel ∧
      (∀ᵐ t ∂timeMeasure T, HasDerivAt vel (coordinateSecondDerivative T hT Q Q1 Q2 c hc hQ H u f t) t) ∧
      ∀ᵐ t ∂timeMeasure T, gram (extendPath hT Q t) (coordinateSecondDerivative T hT Q Q1 Q2 c hc hQ H u f t) =
        (extendPath hT Q t).adjoint (f t - (2 : ℝ) • extendPath hT Q1 t (vel t)) := by
  intro vel
  simp [coordinateSecondDerivative, hw ▸ coordDeriv_prodDeriv _ _ _ _ _ _ hQ hd w]
  have hM : IccPath.HasDerivative hT (mixedPath Q Q1) (mixedDerivativePath T Q Q1 Q2) := by
    intro t
    have := (hasDerivWithinAt_adjoint $ hd t).clm_comp $ hd1 t
    simpa [extendPath]
  have h2w := primitiveTimeLp_ae T hT w
  rcases fieldProduct_h1 T hT _ _ hM _ _ (realPrimitive_absolutelyContinuous ..) h2w $ realPrimitive_hasDerivAt_ae T w with ⟨hC1, hC2, hC3⟩
  rcases fieldProduct_h1 T hT _ _ (gramInversePath_hasDerivWithinAt _ _ _ _ hc hQ _ hd) _ _ (hpAC.sub hC1)
    ((coeFn_sub _ _).trans $ hp.sub hC2) $ (hpder.and hC3).mp $ (coeFn_sub _ _).mono fun t e h ↦ (h.1.sub h.2).congr_deriv e.symm with ⟨hB1, -, hB3⟩
  have hu := hw ▸ show productDerivative hT Q Q1 w =ᵐ[_] _ from fieldProductDerivative_ae T hT Q _ _ w
  have hv_ae : w =ᵐ[timeMeasure T] vel := by
    filter_upwards [hp, momentum_ae T hT Q u, hu, h2w] with t hpt hmt hut h2w
    simp only [vel, ← hpt, hmt, ← h2w]
    symm
    exact inverse_momentum_identity c hc (hQ _) _ _ _ hut
  use hB1, hv_ae, hB3
  filter_upwards [ae_restrict_mem measurableSet_Icc, operatorPath_hasDerivAt_ae _ _ _ _ hd,
    operatorPath_hasDerivAt_ae T hT _ _ hM, hv_ae, hB3, realPrimitive_hasDerivAt_ae T w, hpder,
    (coeFn_add _ _).trans $ ((coeFn_sub _ _).trans $ (momentum_ae T hT Q1 u).sub $ momentum_ae T hT Q _).add $ momentum_ae T hT Q f,
    timeMultiplier_ae T hT H $ primitiveTimeLp hT u, primitiveTimeLp_ae T hT u, hu, h2w]
    with t ht hGt hCt hvt hvdt hx hpt hft h1 h2 hut h2w
  have hbal := hpt.unique $ ((hasDerivWithinAt_univ.1 $ hasDerivWithinAt_gram _ _ _ _ hGt.hasDerivWithinAt).clm_apply hvdt |>.add $ hCt.clm_apply hx).congr_of_eventuallyEq $ .of_forall fun s ↦ by
    simp [extendPath, gramInversePath, gram_inverse_apply]
  erw [hft] at hbal
  simp [vel, extendPath, projIcc_of_mem, ht, h2.trans $ hw ▸ terminalPrimitive_productDerivative _ _ _ _ hd w ⟨t, ht⟩, mixedPath, mixedDerivativePath] at *
  grind [two_smul]

end EulerTransverseFixedStrong

namespace EulerTransverseFixedEndpoint

include hd
variable {T Q Q1} in
theorem fixedFrameDerivative_trace_zero v : initialTrace hT (fixedFrameDerivative hT Q Q1 v) = 0 := by
  erw [initialTrace_productDerivative _ _ _ _ hd, v.2, map_zero]

theorem fixedFrame_energy u v :
    ⟪energyOperator hT H (fixedFrameDerivative hT Q Q1 u), fixedFrameDerivative hT Q Q1 v⟫ = ⟪fixedFrameOperator T hT Q Q1 H u, v⟫ := by
  simp only [energyOperator_inner, fixedFrameOperator_inner, initialPrimitiveTimeLp_eq_primitive_of_trace_zero, fixedFrameDerivative_trace_zero _ hd]
  rfl

variable (L : CLM V (TimeLp T E)) (Y : V) (v : zeroTraceDerivatives (U := U) hT)
variable {T hT Q Q1 H c K}
def fixedEndpointCorrection  :=
  (coerciveInverse _ (fixedCoercivity_pos T hT Q Q1 c hc)
    $ fixedFrameOperator_coercive T hT Q Q1 H c hc hQ hd K hK hH hsmall).comp $ (fixedFrameDerivative hT Q Q1).adjoint.comp $ (energyOperator hT H).comp L

def fixedEndpointDerivative  :=
  L - (fixedFrameDerivative hT Q Q1).comp (fixedEndpointCorrection hc hQ hd hK hH hsmall L)
theorem fixedEndpointCorrection_equation :
    ⟪energyOperator hT H (fixedFrameDerivative hT Q Q1 $ fixedEndpointCorrection hc hQ hd hK hH hsmall L Y),
      fixedFrameDerivative hT Q Q1 v⟫ = ⟪energyOperator hT H (L Y), fixedFrameDerivative hT Q Q1 v⟫ := by
  simp [fixedFrame_energy, hd, fixedEndpointCorrection, adjoint_inner_left]

theorem fixedEndpointDerivative_orthogonal :
    ⟪energyOperator hT H (fixedEndpointDerivative hc hQ hd hK hH hsmall L Y), fixedFrameDerivative hT Q Q1 v⟫ = 0 := by
  simp [fixedEndpointDerivative, inner_sub_left, fixedEndpointCorrection_equation]

theorem momentumPath_ae (hTpos : 0 < T) :
    let u := fixedEndpointDerivative hc hQ hd hK hH hsmall L Y
    momentum T hT Q u =ᵐ[timeMeasure T] momentumPath hT Q Q1 H u := by
  intro u
  rcases weak_derivative_eq_primitive_add_constant T hTpos (momentum T hT Q u) (initialMomentumForcing T hT Q Q1 H u) fun v hv ↦ by
    have ht := fixedEndpointDerivative_orthogonal hc hQ hd hK hH hsmall L Y ⟨v, hv⟩
    simp [↓energyOperator_inner, ↓initialPrimitiveTimeLp_eq_primitive_of_trace_zero, ↓fixedFrameDerivative_trace_zero, fixedFrameDerivative, primitiveTimeLp_productDerivative, hd] at ht
    simp [productDerivative, inner_add_right, momentum, initialMomentumForcing, inner_sub_left, adjoint_inner_left] at ht ⊢
    linarith with ⟨v,hv⟩
  convert (rep_core T hT hv).2.1
  simp [momentumPath, ← momentum.eq_1, hv, initialTrace_constantField, ne_of_gt hTpos]

theorem fixedEndpoint_range (hL : ∀ t, ∃ x, Q t x = initialRealPrimitive T (L Y) t) t :
    ∃ x, Q t x = initialRealPrimitive T (fixedEndpointDerivative hc hQ hd hK hH hsmall L Y) t := by
  rcases hL t with ⟨x, hx⟩
  have h z := initialPrimitive_eq_terminal_sub T hT (fixedFrameDerivative hT Q Q1 z) t
  simp [↓fixedFrameDerivative_trace_zero _ hd, fixedFrameDerivative, terminalPrimitive_productDerivative _ _ _ _ hd, -Subtype.forall] at h
  exact ⟨x - _, by
    rw [map_sub, ← h, hx]
    exact congrArg (· t) (map_sub (initialPrimitive hT) (L Y) _).symm⟩

end EulerTransverseFixedEndpoint

namespace EulerTransverseSourceFrame
def referenceEmbedding (m0 : E) (R : LIsomEquiv U $ referencePlane m0)  :=
  (referencePlane m0).subtypeL.comp R.toContinuousLinearEquiv.toContinuousLinearMap
end EulerTransverseSourceFrame
