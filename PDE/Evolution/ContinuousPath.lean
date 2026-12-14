import PDE.Sobolev.ParameterSobolev
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Continuous-time Bochner path calculus

Integrals and derivatives of continuous Banach-valued paths on compact time intervals, weights,
compositions, finite path tensors, time jets of smooth paths, and bounded tensor paths.
-/

open AddMonoidHomClass ContDiff Continuous ContinuousLinearMap EulerGevrey EulerOperatorGevreyCalculus EulerTransverseGramInverse EulerVolterraConvolution HasDerivAt HasDerivWithinAt Module Set intervalIntegral

set_option maxSynthPendingDepth 5
variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
noncomputable section

section
variable {K} [TopologicalSpace K] [CompactSpace K] {P} [NormedAddCommGroup P] [NormedSpace ℝ P]
-- Merged_ContinuousTimeIntegral
namespace EulerContinuousTimeIntegral

open ContinuousMap LinearMap

variable (A : ContinuousMap K (CLM E F))
def multiplier : CLM (ContinuousMap K E) (ContinuousMap K F) :=
  mkContinuous
    { toFun f := ⟨fun t ↦ A t $ f t, by fun_prop⟩
      map_add' _ _ := by
        ext
        simp
      map_smul' _ _ := by
        ext
        simp }
    ‖A‖ fun f ↦ (norm_le _ $ by positivity).2 fun t ↦
      (A t).le_of_opNorm_le_of_le (norm_coe_le_norm A t) $ norm_coe_le_norm f t

@[simp] theorem multiplier_apply  f  t :
    multiplier A f t = A t (f t) := rfl

theorem multiplier_norm : ‖multiplier A‖ ≤ norm A :=
  mkContinuous_norm_le _ (norm_nonneg A) _

variable [CompleteSpace E] (T) (hT) (f : IccPath T E)

variable {T} in
def realIntegral : ℝ → E :=
  fun t ↦ ∫ s in 0..t, extendPath hT f s

theorem realIntegral_hasDerivAt  t :
    HasDerivAt (realIntegral hT f) (extendPath hT f t) t :=
  (integral_hasStrictDerivAt (extendPath_continuous ..) 0 t).hasDerivAt

def integral : CLEnd (IccPath T E) :=
  mkContinuous
    { toFun f := ⟨fun t ↦ realIntegral hT f t,
        (differentiable_integral_of_continuous $ extendPath_continuous ..).continuous.comp continuous_subtype_val⟩
      map_add' _ _ := by
        ext
        apply integral_add
        all_goals apply intervalIntegrable
        all_goals fun_prop
      map_smul' _ _ := by
        ext
        apply integral_smul }
    T fun f ↦ (norm_le _ $ by positivity).2 fun t ↦ le_trans (norm_integral_le_of_norm_le_const fun s _ ↦ extendPath_norm_le ..) $ by
      grw [sub_zero, abs_of_nonneg t.2.1, t.2.2, mul_comm]

@[simp] theorem integral_apply  t :
    integral T hT f t = realIntegral hT f t := rfl

@[simp] theorem integral_initial :
    integral T hT f ⟨0,le_rfl,hT⟩ = 0 :=
  integral_same

theorem deriv_zero_const {g : ℝ → F} (hg : ∀ s ∈ EvolutionInterval T, HasDerivWithinAt g 0 (EvolutionInterval T) s) (t : EvolutionInterval T) : g t = g 0 := by
  simpa [sub_eq_zero] using norm_image_sub_le_of_norm_deriv_le_segment' hg (fun _ _ ↦ le_of_eq norm_zero) t t.2

theorem integral_hasDerivWithinAt  t :
    HasDerivWithinAt (extendPath hT $ integral T hT f) (f t) (EvolutionInterval T) t :=
  congr_deriv (congr_of_mem (realIntegral_hasDerivAt ..).hasDerivWithinAt (fun _ ↦ IccExtend_of_mem hT _) t.2) $ IccExtend_val ..

theorem eq_initial_add_integral a
    (ha : ∀ t, HasDerivWithinAt a (f t) (EvolutionInterval T) t)
    (t : EvolutionInterval T) : a t = a 0 + integral T hT f t := by
  simpa [extendPath, realIntegral, sub_eq_iff_eq_add] using deriv_zero_const T (Subtype.forall.1 fun s ↦ congr_deriv (sub (ha s) $ integral_hasDerivWithinAt T hT f s) $ sub_self _) t

end EulerContinuousTimeIntegral
open EulerContinuousTimeIntegral

-- Merged_ContinuousPathCalculus
namespace EulerContinuousPathCalculus

def coefficientLinear : LinMap C(K,CLM E F) (CLM (ContinuousMap K E) $ ContinuousMap K F) where
  toFun := multiplier
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def coefficientMap : CLM C(K,CLM E F) (CLM (ContinuousMap K E) $ ContinuousMap K F) where
  toLinearMap := coefficientLinear
  cont := continuous_of_bound (coefficientLinear (K := K) (E := E)) 1 fun A ↦ le_of_le_of_eq (multiplier_norm A) (one_mul _).symm

@[simp] theorem coefficientMap_apply (A : ContinuousMap K $ CLM E F) : coefficientMap A = multiplier A := rfl

theorem coefficientMap_norm : ‖coefficientMap (K := K) (E := E) (F := F)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one $ by simpa using multiplier_norm

/-- Evaluate a continuous family of operators on a constant input. -/
def curryOperators  :=
  ((compL ℝ E (ContinuousMap K E) $ ContinuousMap K F).flip $ const ℝ K).comp coefficientMap

theorem multiplier_hasDerivWithinAt {T} hT
    {A A' : IccPath T $ CLM E F} {u u'}  t
    (hA : HasDerivWithinAt (extendPath hT A) (A' t) (EvolutionInterval T) t)
    (hu : HasDerivWithinAt (extendPath hT u) (u' t) (EvolutionInterval T) t) :
    HasDerivWithinAt (extendPath hT $ multiplier A u)
      ((multiplier A' u + multiplier A u') t) (EvolutionInterval T) t :=
  congr_deriv (hA.clm_apply hu) $ by simp [extendPath]

variable {A : P → ContinuousMap K (CLM E F)}

theorem contDiff_multiplier {n} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n fun x ↦ multiplier $ A x :=
  (coefficientMap.contDiff.comp hA :)

theorem multiplier_bound (hA : ContDiff ℝ ∞ A)
    {R C d}
    (hb : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant R d n)  n  x :
    ‖iteratedFDeriv ℝ n (fun y ↦ multiplier $ A y) x‖ ≤ C*majorant R d n :=
  contraction_bound (L := coefficientMap (K := K) (E := E) (F := F)) coefficientMap_norm hA hb n x

theorem contDiff_apply f {n} (hA : ContDiff ℝ n A) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun x ↦ multiplier (A x) $ f x :=
  clm_apply (contDiff_multiplier hA) hf

end EulerContinuousPathCalculus

-- Merged_ContinuousTimeWeight
namespace EulerContinuousTimeWeight

variable (g : ContinuousMap K ℝ)

def weight :=
  multiplier ⟨fun t ↦ g t • ContinuousLinearMap.id ℝ E,
    by fun_prop⟩

variable (hg : ∀ t, 0 < g t)
def reciprocal : ContinuousMap K ℝ :=
  ⟨fun t ↦ (g t)⁻¹, g.continuous.inv₀ (ne_of_gt $ hg ·)⟩

def normalize : CLEnd (ContinuousMap K E) :=
  weight $ reciprocal g hg

variable (f : ContinuousMap K E)
@[simp] theorem weight_apply  t :
    weight g f t = g t • f t := rfl

@[simp] theorem normalize_apply  t :
    normalize g hg f t = (g t)⁻¹ • f t := rfl

theorem normalize_weight :
    normalize g hg (weight g f) = f := by
  ext
  simp [hg, ne_of_gt]

theorem weight_normalize :
    weight g (normalize g hg f) = f := by
  ext
  simp [hg, ne_of_gt]

end EulerContinuousTimeWeight

-- Merged_ContinuousPathComposition
namespace EulerContinuousPathComposition
open ContinuousMap

theorem postcomposition_norm {A : CLM E F} :
    ‖A.compLeftContinuous ℝ K‖ ≤ norm A :=
  opNorm_le_bound _ (norm_nonneg A) fun p ↦ (norm_le _ $ by positivity).2 fun t ↦
    le_opNorm_of_le A $ norm_coe_le_norm p t

variable {E : Type*} {U} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def adjointMap  :=
  (realAdjoint (U := U) (E := E)).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem adjointMap_apply (A : ContinuousMap K $ CLM U E)  t :
    adjointMap A t = (A t).adjoint := rfl

variable (A : P → ContinuousMap K (CLM U E))
theorem contDiff_adjoint {n} (hA : ContDiff ℝ n A) :
    ContDiff ℝ n fun x ↦ adjointMap $ A x := by fun_prop

end EulerContinuousPathComposition

-- Merged_FinitePathTensor
variable [FiniteDimensional ℝ E]
namespace EulerFinitePathTensor
open ContinuousMultilinearMap ContinuousMap LinearMap

/-! A continuous multilinear map with continuous-path values gives a
genuine continuous path of tensors. Finite spatial coordinates_FinitePathTensor establish
continuity; the actual operator norm is preserved without a coordinate
count in the bound. -/

variable {ι : Type*} [Fintype ι] (b : Basis ι ℝ E) (n : ℕ)
def coordinates :
    CLM (CMLM n E V) ((Fin n → ι) → V) :=
  ContinuousLinearMap.pi fun w ↦
    (ContinuousLinearMap.id ℝ $ CMLM n E V).flipMultilinear fun i ↦ b $ w i

def reassembly :
    CLM ((Fin n → ι) → V) (CMLM n E V) :=
  haveI : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  ((coordinates b n).toLinearMap.leftInverse).toContinuousLinearMap

omit [FiniteDimensional ℝ E] in
theorem reassembly_coordinates (A : CMLM n _ V) :
    reassembly b n (coordinates b n A) = A :=
  leftInverse_apply_of_inj
    (ker_eq_bot.mpr fun _ _ h ↦
      toMultilinearMap_injective $
        Basis.ext_multilinear _ $ congrFun h) A

variable (A : CMLM n E (ContinuousMap K V))
def tensorPath : ContinuousMap K (CMLM n E V) where
  toFun t := reassembly (finBasis ℝ E) n fun w ↦ A (fun i ↦ finBasis ℝ E $ w i) t
  continuous_toFun := by fun_prop

omit [CompactSpace K] in
@[simp] theorem tensorPath_apply  t  v : tensorPath n A t v = A v t :=
  DFunLike.congr_fun (reassembly_coordinates _ n $ (evalCLM ℝ t).compContinuousMultilinearMap A) v

def tensorPathMap :
    CLM (CMLM n E $ ContinuousMap K V) C(K, CMLM n E V) :=
  let L : LinMap (CMLM n E $ ContinuousMap K V) C(K, CMLM n E V) :=
    { toFun := tensorPath n
      map_add' _ _ := by
        ext
        simp
      map_smul' _ _ := by
        ext
        simp }
  ⟨L, continuous_of_bound L 1 fun A ↦ (norm_le _ $ by positivity).2 fun t ↦
      opNorm_le_bound (by positivity) fun v ↦ by simpa [L] using le_trans (norm_coe_le_norm _ t) $ le_opNorm A v⟩

theorem tensorPath_iteratedFDeriv {f : E → ContinuousMap K V} (hf : ContDiff ℝ ∞ f)
     n  x  t :
    tensorPathMap n (iteratedFDeriv ℝ n f x) t =
      iteratedFDeriv ℝ n (f · t) x :=
  (reassembly_coordinates _ n $ (evalCLM ℝ t).compContinuousMultilinearMap _).trans ((evalCLM ℝ t).iteratedFDeriv_comp_left hf.contDiffAt natCastLeInftyPS).symm

end EulerFinitePathTensor
open EulerFinitePathTensor

-- Merged_FinitePathTensorIntegral
/-! The actual tensor-path map commutes with the initial value and the
Bochner time integral. These identities permit differentiation of a
path-space integral equation at every spatial order. -/

theorem EulerFinitePathTensor.tensorPath_integral {T} hT n
    (A : CMLM n E $ IccPath T V) :
    tensorPathMap n (compContinuousMultilinearMap (integral T hT) A) =
      integral T hT (tensorPathMap n A) := by
  ext t v
  simpa [extendPath, realIntegral, tensorPathMap] using intervalIntegral_comp_comm (ContinuousMultilinearMap.apply ℝ _ V v) $ intervalIntegrable (extendPath_continuous T hT $ tensorPathMap n A) 0 t

-- Merged_SmoothPathTimeJets
namespace EulerSmoothPathTimeJets
/-! An actual smooth family of time paths carries the differentiated time
equation at every spatial order. This is proved by the bounded Bochner
integral identity, rather than assumed commutation of derivatives. -/

variable (T) (hT) (f q : E → IccPath T V) (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)

def jetFamily n (x : E) : IccPath T (CMLM n E V) :=
  tensorPathMap n $ iteratedFDeriv ℝ n f x

include hf
theorem jetFamily_apply n  x  t :
    jetFamily T f n x t = iteratedFDeriv ℝ n (f · t) x :=
  tensorPath_iteratedFDeriv hf ..

include hq in
theorem jetFamily_hasDerivWithinAt (hd : ∀ x t, HasDerivWithinAt (extendPath hT $ f x) (q x t) (EvolutionInterval T) t) n  x t :
    HasDerivWithinAt (extendPath hT $ jetFamily T f n x)
      (jetFamily T q n x t) (EvolutionInterval T) t := by
  unfold jetFamily
  have h0 := comp (ContinuousMap.evalCLM ℝ ⟨0,le_rfl,hT⟩).contDiff hf
  rw [show f = const ℝ _ ∘ (ContinuousMap.evalCLM ℝ _ ∘ f) + integral _ hT ∘ _ by ext y t; simpa [extendPath] using eq_initial_add_integral T hT _ _ (hd y) t,
    iteratedFDeriv_add_apply (((const ℝ _).contDiff.comp h0).contDiffAt.of_le natCastLeInftyPS) $ ((integral T hT).contDiff.comp hq).contDiffAt.of_le natCastLeInftyPS,
    iteratedFDeriv_comp_left _ h0.contDiffAt natCastLeInftyPS, iteratedFDeriv_comp_left _ hq.contDiffAt natCastLeInftyPS, map_add, tensorPath_integral, show ∀ A, tensorPathMap _ _ = const ℝ _ A by intro; ext; simp [tensorPathMap] ]
  exact const_add _ $ integral_hasDerivWithinAt ..

end EulerSmoothPathTimeJets

open Matrix Finset LinearMap Norms.Elementwise in
theorem EulerLinearEvolutionDeterminant.operatorJacobi (F M : ℝ → CLEnd E)  {S}  t
    (hF : HasDerivWithinAt F ((M t).comp $ F t) S t) :
    HasDerivWithinAt (fun s ↦ (F s).det)
      (trace ℝ E (M t).toLinearMap * (F t).det) S t := by
  let b := finBasis ℝ E
  let D : ContinuousMultilinearMap ℝ (fun _ : Fin (finrank ℝ E) ↦ _) ℝ :=
    ⟨detRowAlternating.toMultilinearMap, continuous_id.matrix_det⟩
  simp only [← det_toMatrix b, trace_eq_matrix_trace ℝ b]
  exact ((D.hasFDerivAt _).comp_hasDerivWithinAt t $ (((toMatrix b b).toLinearMap ∘ₗ coeLM ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hF).congr_deriv $ toMatrix_comp ..).congr_deriv $ (D.linearDeriv_apply _ _).trans $ by
      simp only [Matrix.trace, sum_mul, mul_apply_eq_vecMul, vecMul_eq_sum]
      exact sum_congr rfl fun i _ ↦ det_updateRow_sum ..
end
open EulerContinuousTimeIntegral EulerFinitePathTensor

-- Merged_ContinuousBoundedTensor
namespace EulerContinuousBoundedTensor
open ContinuousMap

/-! Transposing a tensor with continuous bounded path values gives an
actual continuous path of bounded tensor fields. Finite coordinates prove
continuity; the norm estimate uses the original multilinear map directly
and therefore has constant one. -/

variable {K X} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X] [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
def tupleBounded :
    CLM (ι → BoundedContinuousFunction X V) (BoundedContinuousFunction X $ ι → V) := by
  classical
  exact ∑ i : ι,
    ((single ℝ (fun _ ↦ V) i).compLeftContinuousBounded X).comp
      (proj i)

def coordinatePath (b : Basis ι ℝ E) n
    (u : (Fin n → ι) → ContinuousMap K (BoundedContinuousFunction X V)) : ContinuousMap K (BoundedContinuousFunction X $ CMLM n E V) where
  toFun t := (reassembly (V := V) b n).compLeftContinuousBounded X
    $ tupleBounded (u · t)
  continuous_toFun := by fun_prop

omit [CompactSpace K] [FiniteDimensional ℝ E] in
theorem coordinatePath_eq {b : Basis ι ℝ E} {n}
    {u : (Fin n → ι) → ContinuousMap K (BoundedContinuousFunction X V)} {t x}
     A (hu : ∀ w, u w t x = A (fun i ↦ b $ w i)) :
    coordinatePath b n u t x = A :=
  (congrArg _ $ funext $ by classical simpa [tupleBounded, coordinates] using hu).trans $ reassembly_coordinates ..

end EulerContinuousBoundedTensor
