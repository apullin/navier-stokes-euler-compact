import PDE.Evolution.TimeH1
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-!
# Smooth time-dependent fields and Lipschitz flows

Bounded evaluation and differentiation, smooth time-dependent vector fields and their calculus,
bounded Lipschitz flows with continuity in the data, graph-invariant flows, and the translation
and reflection symmetries of fixed-coefficient problems.
-/

set_option maxSynthPendingDepth 5
variable {F K U V W X α : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [TopologicalSpace α]
noncomputable section
variable (T : ℝ)
open scoped ContDiff NNReal Topology RealInnerProductSpace
open ContinuousLinearMap EulerContinuousTimeIntegral Function EulerContinuousPathCalculus Real EulerTransverseGramInverse EulerMeanVariationalOperator EulerMeanVariationalInverse EulerHilbertCoerciveTransport EulerTimeLpGramInverse EulerTimeH1OperatorProduct EulerTerminalTimePrimitive EulerOperatorGevreyCalculus Set EulerSmoothLimit BoundedContinuousFunction MeasureTheory EulerVolterraConvolution EulerTimeLp EulerTimeLpBoundedMap EulerMeanSolenoidal EulerLiftedPressure

-- Merged_BoundedEvaluationDifferentiation
/-! Joint differentiation through uniformly bounded evaluation operators.
Strong continuity on the derivative vector suffices; operator-norm continuity
or differentiability of the whole family of evaluation maps is unnecessary. -/

open Asymptotics in
theorem EulerBoundedEvaluation.hasFDerivAt {X H V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup V] [NormedSpace ℝ V] (E : X → CLM H V) C (hE : ∀ x, ‖E x‖ ≤ C)
    u u' t x
    (hu : HasDerivAt u u' t) (D : CLM X V)
    (hx : HasFDerivAt (E · (u t)) D x)
    (hc : ContinuousAt (E · u') x) :
    HasFDerivAt (fun q : ℝ × X ↦ E q.2 $ u q.1)
      (((toSpanSingleton ℝ $ E x u').comp $ fst ℝ ℝ X) + D.comp (snd ℝ ℝ X)) (t,x) := by
  apply hasFDerivAt_iff_isLittleO.mpr
  apply ((((isBigO_of_le' _ fun q ↦ (E q.2).le_of_opNorm_le (hE _) _).trans_isLittleO (hu.hasFDerivAt.comp _ hasFDerivAt_fst (𝕜 := ℝ)).isLittleO).add (by
    have h := (isBigO_refl (·.1-t) _).smul_isLittleO $ (isLittleO_one_iff ℝ).mpr $ tendsto_sub_nhds_zero_iff.2 $ hc.tendsto.comp $ continuous_snd.tendsto (t,x)
    simp at h
    exact h.trans_isBigO isBigO_fst_prod)).add (hx.comp _ hasFDerivAt_snd (𝕜 := ℝ)).isLittleO).congr_left
  intro
  simp
  module

-- Merged_BoundedPathFamily
namespace EulerBoundedPathFamily

/-! Uniform bounds on a genuine time derivative turn a continuous family
of paths into a continuous path of bounded fields. -/

variable [TopologicalSpace X] (hT : 0 ≤ T) (f q : X → IccPath T V) (hf : Continuous f) (C D : ℝ) (hC : ∀ t x, ‖f x t‖ ≤ C) (hD : 0 ≤ D) (hq : ∀ t x, ‖q x t‖ ≤ D) (hd : ∀ x t, HasDerivWithinAt (extendPath hT $ f x) (q x t) (EvolutionInterval T) t)

def boundedPath : IccPath T (BoundedContinuousFunction X V) where
  toFun t := ofNormedAddCommGroup (f · t) (by fun_prop) C $ hC t
  continuous_toFun := (LipschitzWith.of_dist_le' (K := D) fun s t ↦ (dist_le $ by positivity).2 fun x ↦ by
      simpa [extendPath, dist_eq_norm, Subtype.dist_eq] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := extendPath hT $ f x) (f' := extendPath hT $ q x)
        (fun r hr ↦ by simpa [extendPath, projIcc_of_mem hT hr] using hd x ⟨r,hr⟩)
        (fun r hr ↦ by simpa [extendPath, projIcc_of_mem hT hr] using hq ⟨r,hr⟩ x)
        (convex_Icc _ _) t.property s.property).continuous

end EulerBoundedPathFamily

-- Merged_BoundedFieldCalculus
namespace EulerBoundedFieldCalculus
section
open EulerGevrey

section

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] (B : CLM E (CLM F G)) (f : BoundedContinuousFunction α E) (g : BoundedContinuousFunction α F)

def bilinearValue :=
  ofNormedAddCommGroup (fun x ↦ B (f x) $ g x)
    (by fun_prop) (norm B*norm f*norm g)
    fun x ↦ le_trans (le_opNorm₂ B _ _) $ by gcongr <;> apply norm_coe_le_norm

attribute [local simp] bilinearValue in
def bilinearLinear : LinMap (BoundedContinuousFunction α E) (LinMap (BoundedContinuousFunction α F) $ BoundedContinuousFunction α G) where
  toFun f :=
    { toFun := bilinearValue B f
      map_add' g h := by aesop
      map_smul' r g := by aesop }
  map_add' f g := by aesop
  map_smul' r f := by aesop

def bilinearMap : CLM (BoundedContinuousFunction α E) (CLM (BoundedContinuousFunction α F) $ BoundedContinuousFunction α G) :=
  (bilinearLinear B).mkContinuous₂ ‖B‖ fun f g ↦ (norm_ofNormedAddCommGroup_le _ (by positivity) _ : ‖bilinearValue B f g‖ ≤ _)

end

section

variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup E] [NormedSpace ℝ E]

def compositionMap : CLM (α →ᵇ CLM E F) (CLM (α →ᵇ CLM U E) $ α →ᵇ CLM U F) :=
  bilinearMap $ compL ℝ U E F

def pathCompositionMap : CLM C(K,α →ᵇ CLM E F) (CLM C(K,α →ᵇ CLM U E) C(K,α →ᵇ CLM U F)) :=
  coefficientMap.comp
    $ compositionMap.compLeftContinuous ℝ K

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {A : P → ContinuousMap K (α →ᵇ CLM E F)} {B : P → ContinuousMap K (α →ᵇ CLM U E)}

theorem pathComposition_contDiff {n} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n fun y ↦ pathCompositionMap (A y) $ B y := by
  fun_prop

theorem pathComposition_bound (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    {R C D} (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) {c d}
    (hbA : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant R c n)
    (hbB : ∀ n x, ‖iteratedFDeriv ℝ n B x‖ ≤ D*majorant R d n) n x :
    ‖iteratedFDeriv ℝ n (fun y ↦ pathCompositionMap (A y) $ B y) x‖ ≤ (3*C*D)*majorant R (c+d) n :=
  by apply bilinear_bound (opNorm_le_bound₂ _ zero_le_one fun A B ↦ (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ (norm_le $ by positivity).2 fun x ↦ le_trans (opNorm_comp_le _ _) $ by
        rw [one_mul]; gcongr <;> exact le_trans (norm_coe_le_norm ..) $ ContinuousMap.norm_coe_le_norm ..) <;> assumption

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def adjointMap : CLM (α →ᵇ CLM U E) (α →ᵇ CLM E U) :=
  realAdjoint.compLeftContinuousBounded α

@[simp] theorem adjointMap_apply (A : α →ᵇ CLM U E) x : adjointMap A x = (A x).adjoint := rfl

def pathAdjointMap : CLM C(K,α →ᵇ CLM U E) C(K,α →ᵇ CLM E U) :=
  adjointMap.compLeftContinuous ℝ K

theorem pathAdjointMap_norm : ‖(pathAdjointMap : CLM C(K,α →ᵇ CLM U E) _)‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun A ↦ (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ (norm_le $ by positivity).2 fun x ↦ le_of_eq_of_le (adjoint.norm_map _) $ le_trans (norm_coe_le_norm ..) $ by simpa using A.norm_coe_le_norm t

end

-- Merged_BoundedFieldMultilinear

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, NormedAddCommGroup $ V i] [∀ i, NormedSpace ℝ $ V i] [NormedSpace ℝ W] (L : ContinuousMultilinearMap ℝ V W) (f : ∀ i, α →ᵇ V i)

def multilinearValue  :=
  ofNormedAddCommGroup (fun x ↦ L (f · x))
    (by fun_prop)
    (norm L * ∏ i, ‖f i‖) fun x ↦ le_trans (L.le_opNorm _) $ by gcongr; apply norm_coe_le_norm

def multilinearAlgebra :
    MultilinearMap ℝ (α →ᵇ V ·) $ BoundedContinuousFunction α W := by
  classical
  refine MultilinearMap.mk' (multilinearValue L) ?_ ?_ <;> intros <;> ext x <;> simp [multilinearValue, apply_update fun _ (g : BoundedContinuousFunction α _) ↦ g x]

end EulerBoundedFieldCalculus

-- Merged_BoundedCoefficientSmooth
namespace EulerMeanCoefficients
section

variable {V : Type*} [NormedAddCommGroup V] (A : BoundedContinuousFunction Space V)

def translated a :=
  compContinuous A ⟨fun x ↦ x+a, by fun_prop⟩

@[simp] theorem translated_apply a x :
    translated A a x = A (x+a) := rfl
@[simp] theorem translated_zero : translated A 0 = A := by
  bound

variable [NormedSpace ℝ V]

def constDirection  :=
  ({ toFun := const Space
     map_add' _ _ := rfl
     map_smul' _ _ := rfl } :
    LinMap Space $ BoundedContinuousFunction Space Space).mkContinuous 1 fun v ↦ by rw [one_mul]; exact norm_const_le v

/-- A bounded field of linear maps applied to a spatially constant direction. -/
def derivativeBundling : CLM (BoundedContinuousFunction Space $ CLM Space V) (CLM Space $ BoundedContinuousFunction Space V) :=
  ((compL ℝ Space (BoundedContinuousFunction Space Space) $ BoundedContinuousFunction Space V).flip constDirection).comp
    $ EulerBoundedFieldCalculus.bilinearMap $ ContinuousLinearMap.id ℝ $ CLM Space V

theorem multiplier_translation A a u :
    translation a (multiplier A u) = multiplier (translated A a) (translation a u) := by
  ext1
  filter_upwards [translation_ae a $ multiplier A u,
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae
      $ multiplier_ae A u, multiplier_ae (translated A a) $ translation a u,
    translation_ae a u]
  intros
  simp_all

end

-- Merged_MeanCoefficientPath

def translateCoefficientPath (A : ContinuousMap K $ BoundedContinuousFunction Space V) a :=
  (compContinuousCLM V ℝ
    ⟨fun x ↦ x+a, by fun_prop⟩).compLeftContinuous ℝ K A

end EulerMeanCoefficients

-- Merged_SmoothTimeField
section

universe u v w z

structure SmoothTimeField (K : Type u) (E : Type w) (V : Type v) [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  field : ContinuousMap K (BoundedContinuousFunction E V)
  smooth : ∀ t, ContDiff ℝ ∞ (field t : E → V)
  jet : (n : ℕ) → ContinuousMap K (BoundedContinuousFunction E (CMLM n E V))
  jet_eq : ∀ n t x, jet n t x = iteratedFDeriv ℝ n (field t : E → V) x

namespace SmoothTimeField

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type z} [NormedAddCommGroup W] [NormedSpace ℝ W]
instance : CoeFun (SmoothTimeField K E V) fun _ ↦ K → BoundedContinuousFunction E V := ⟨(·.field)⟩

def mapPath (L : CLM V W)  :=
  (L.compLeftContinuousBounded E).compLeftContinuous ℝ K

variable (L : CLM V W) (A : SmoothTimeField K E V)
def map : SmoothTimeField K E W where
  field := mapPath L A.field
  smooth t := L.contDiff.comp $ A.smooth t
  jet n := mapPath (compContinuousMultilinearMapL ℝ (fun _ ↦ E) V W L) $ A.jet n
  jet_eq n t x := by
    erw [L.iteratedFDeriv_comp_left (A.smooth t).contDiffAt natCastLeInftyPS, ← A.jet_eq]
    rfl

@[simp] theorem map_apply t x :
    A.map L t x = L (A t x) := rfl

theorem map_jet_norm_le n :
    ‖(A.map L).jet n‖ ≤ norm L * ‖A.jet n‖ :=
  (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦
    (norm_le $ by positivity).2 fun x ↦
      le_trans (L.norm_compContinuousMultilinearMap_le _) $ by gcongr; exact le_trans (norm_coe_le_norm ..) $ ContinuousMap.norm_coe_le_norm ..

variable {J : Type z} [TopologicalSpace J] [CompactSpace J] (A : SmoothTimeField K E V) (f : ContinuousMap J K)
def compTime : SmoothTimeField J E V where
  field := A.field.comp f
  smooth t := smooth A $ f t
  jet n := (jet A n).comp f
  jet_eq n t x := jet_eq A n (f t) x

@[simp] theorem compTime_apply t x :
    compTime A f t x = A (f t) x := rfl

theorem compTime_jet_norm n :
    ‖(A.compTime f).jet n‖ ≤ ‖A.jet n‖ :=
  (BoundedContinuousFunction.mkOfCompact $ A.jet n).norm_compContinuous_le f

abbrev comp := compTime A f

variable (A : SmoothTimeField K E V)
def derivativeField  :=
  mapPath (continuousMultilinearCurryFin1 ℝ E V).toContinuousLinearEquiv.toContinuousLinearMap
    $ A.jet 1

theorem derivativeField_eq t x :
    A.derivativeField t x = fderiv ℝ (A t) x := by
  ext
  simp [derivativeField, mapPath, AddMonoidHom.compLeftContinuous, A.jet_eq]

theorem taylor t a b : ‖A t b - A t a - A.derivativeField t a (b-a)‖ ≤ ‖A.jet 2‖ * ‖b-a‖^2 := by
  simpa [derivativeField_eq A] using norm_linearization_remainder_le (smooth A t) _ (fun x ↦ by rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv, ← jet_eq A]; exact le_trans (norm_coe_le_norm ..) $ ContinuousMap.norm_coe_le_norm ..) a $ b-a

def derivativeJet n  :=
  mapPath (continuousMultilinearCurryRightEquiv' ℝ n E V).toContinuousLinearEquiv.toContinuousLinearMap
    $ A.jet $ n+1

def derivative : SmoothTimeField K E (CLM E V) where
  field := A.derivativeField
  smooth t := funext (derivativeField_eq A t) ▸ (smooth A t).fderiv_right le_rfl
  jet := A.derivativeJet
  jet_eq n t x := by
    simp [derivativeJet, mapPath, AddMonoidHom.compLeftContinuous, A.jet_eq, iteratedFDeriv_succ_eq_comp_right, funext (A.derivativeField_eq t)]

-- Merged_SmoothTimeFieldFromPaths

/-! Constructing literal bounded smooth coefficient paths from an actual
smooth path family and uniform bounds on its differentiated evolution. -/

open EulerSmoothPathTimeJets EulerBoundedPathFamily EulerFinitePathTensor

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hT : 0 ≤ T) (f q : E → IccPath T V) (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q) (hd : ∀ x t, HasDerivWithinAt (extendPath hT $ f x) (q x t) (EvolutionInterval T) t) (C D : ℕ → ℝ) (hC : ∀ n t x, ‖iteratedFDeriv ℝ n (f · t) x‖ ≤ C n) (hD : ∀ n t x, ‖iteratedFDeriv ℝ n (q · t) x‖ ≤ D n)

def ofPathFamily : SmoothTimeField (EvolutionInterval T) E V where
  field := boundedPath T hT f q hf.continuous (C 0) (D 0)
    (by simpa using hC 0) (le_trans (norm_nonneg _) $ hD 0 ⟨0,le_rfl,hT⟩ 0)
    (by simpa using hD 0) hd
  smooth t := by
    exact (ContinuousMap.evalCLM ℝ t).contDiff.comp hf
  jet n := boundedPath T hT (jetFamily T f n) (jetFamily T q n)
    ((tensorPathMap n).continuous.comp $ hf.continuous_iteratedFDeriv natCastLeInftyPS) (C n) (D n)
    (by simpa [jetFamily_apply T f hf n] using hC n)
    (le_trans (norm_nonneg _) $ hD n ⟨0,le_rfl,hT⟩ 0)
    (by simpa [jetFamily_apply T q hq n] using hD n)
    $ by apply jetFamily_hasDerivWithinAt <;> assumption
  jet_eq n t x := jetFamily_apply _ _ hf ..

-- Merged_SmoothTimeFieldOrdinary
-- Merged_SmoothTimeSuperposition

variable {K E : Type u} [TopologicalSpace K] [CompactSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (A : SmoothTimeField K E V)
def superposition (u : ContinuousMap K E) : ContinuousMap K V where
  toFun t := A t $ u t
  continuous_toFun := by fun_prop

variable (u : ContinuousMap K E)
theorem superposition_hasFDerivAt :
    HasFDerivAt A.superposition (multiplier (A.derivative.superposition u)) u :=
  hasFDerivAt_of_quadratic $ .of_forall fun v ↦ (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ le_trans (A.taylor t (u t) $ v t) $ mul_le_mul_of_nonneg_left (by gcongr; exact (v-u).norm_coe_le_norm t) $ norm_nonneg _

theorem superposition_contDiff :
    ContDiff ℝ ∞ A.superposition := by
  apply contDiff_infty.2
  intro n
  induction n generalizing V
  · exact contDiff_zero.2 $ Differentiable.continuous fun u ↦ (A.superposition_hasFDerivAt u).differentiableAt
  next _ ih _ _ =>
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, contDiff_multiplier $ ih A.derivative, A.superposition_hasFDerivAt⟩

end SmoothTimeField

-- Merged_SmoothCoefficientPath
variable {K : Type u} [TopologicalSpace K] [CompactSpace K] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace EulerMeanCoefficients

abbrev mapCoefficientPath
    {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : CLM V W) :
    CLM C(K, BoundedContinuousFunction Space V) C(K, BoundedContinuousFunction Space W) :=
  SmoothTimeField.mapPath L

variable (K V) in
abbrev SmoothCoefficientPath :=
  SmoothTimeField K Space V

end EulerMeanCoefficients

namespace SmoothTimeField
open EulerMeanCoefficients
abbrev toSmoothCoefficientPath (A : SmoothTimeField K Space V) : SmoothCoefficientPath K V := A
end SmoothTimeField

namespace EulerMeanCoefficients.SmoothCoefficientPath
variable (A : SmoothCoefficientPath K V)

theorem translation_hasFDerivAt a :
    HasFDerivAt (translateCoefficientPath A.field)
      ((curryOperators.comp $ (derivativeBundling (V := V)).compLeftContinuous ℝ K) $
        translateCoefficientPath A.derivative.field a) a :=
  hasFDerivAt_of_quadratic $ .of_forall fun b ↦ (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ (norm_le $ by positivity).2 fun x ↦ add_sub_add_left_eq_sub b a x ▸ A.taylor t (x+a) (x+b)

theorem translation_contDiff :
    ContDiff ℝ ∞ (translateCoefficientPath A.field) := by
  apply contDiff_infty.2
  intro n
  induction n generalizing V
  · exact contDiff_zero.2 $ Differentiable.continuous fun a ↦ (translation_hasFDerivAt A a).differentiableAt
  next _ ih _ _ =>
    exact contDiff_succ_iff_hasFDerivAt.2 ⟨_, (ih A.derivative).continuousLinearMap_comp _, A.translation_hasFDerivAt⟩

end EulerMeanCoefficients.SmoothCoefficientPath
end

namespace EulerMeanCoefficients
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable (V) in
/-- A bounded spatial coefficient is a smooth coefficient path at one time. -/
structure BoundedSmoothField where
  path : SmoothCoefficientPath Unit V

namespace BoundedSmoothField
variable (A : BoundedSmoothField V)

abbrev field := path A ()
instance : CoeFun (BoundedSmoothField V) fun _ ↦ Space → V := ⟨fun A ↦ A.field⟩

def ofTime {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (F : SmoothCoefficientPath K V) (t : K) : BoundedSmoothField V :=
  ⟨F.compTime $ ContinuousMap.const Unit t⟩

end BoundedSmoothField
end EulerMeanCoefficients

-- Merged_BoundedFieldPullback
namespace EulerBoundedFieldPullback

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]

def pullback (A : BoundedContinuousFunction E V) (d : BoundedContinuousFunction E E) :=
  ofNormedAddCommGroup (fun x ↦ A $ x+d x)
    (by fun_prop) ‖A‖
    (fun x ↦ norm_coe_le_norm A _)

variable {K : Type*} [TopologicalSpace K] (A : ContinuousMap K (BoundedContinuousFunction E V)) (d : ContinuousMap K (BoundedContinuousFunction E E)) (L : ℝ≥0) (hL : ∀ t, LipschitzWith L $ A t)

def pathPullback : ContinuousMap K (BoundedContinuousFunction E V) :=
  ⟨fun t ↦ ofNormedAddCommGroup (fun x ↦ A t $ x + d t x) (by fun_prop) ‖A t‖
    (fun x ↦ (A t).norm_coe_le_norm _), continuous_iff_continuousAt.2 fun t ↦ tendsto_sub_nhds_zero_iff.1 $ squeeze_zero_norm
    (fun s ↦ (norm_le $ by positivity).2 fun x ↦ le_trans (norm_sub_le_norm_sub_add_norm_sub ..) $ add_le_add ((A s - A t).norm_coe_le_norm _) $ (hL t).norm_sub_le_of_le $ le_trans (by simp) $ (d s - d t).norm_coe_le_norm x) $ Continuous.tendsto' (by fun_prop) _ _ (by simp)⟩

end EulerBoundedFieldPullback

-- Merged_BoundedTensorCoordinates

-- Merged_CompactSmoothTimeField

/-! Jointly smooth spatially compact families define smooth time fields.
The compact support is common to the time slices, so compact joint continuity
upgrades to continuity in the uniform spatial norm at every derivative order. -/

namespace EulerCompactSmoothTimeField
variable {P E V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set P} {u : P × E → V} (hu : ContDiffOn ℝ ∞ u (s ×ˢ univ))

include hu
/-- Taking a spatial derivative preserves joint smoothness on an arbitrary
parameter set. Only the spatial domain needs unique derivatives. -/
theorem contDiffOn_spatial_fderiv :
    ContDiffOn ℝ ∞ (fun z : P × E ↦ fderiv ℝ (fun x ↦ u (z.1, x)) z.2)
      (s ×ˢ univ) := by
  intro z hz
  simp [← fderivWithin_univ]
  exact ContDiffWithinAt.fderivWithin ((hu z hz).comp (z, z.2) (by fun_prop) fun _ _ ↦ by simp_all) contDiffWithinAt_snd uniqueDiffOn_univ le_rfl hz $ subset_univ _

/-- Every actual spatial jet is jointly smooth, including at the boundary of
the parameter set. -/
theorem contDiffOn_spatial_jet n :
    ContDiffOn ℝ ∞
      (fun z : P × E ↦ iteratedFDeriv ℝ n (fun x ↦ u (z.1, x)) z.2)
      (s ×ˢ univ) := by
  induction n
  · simp only [iteratedFDeriv_zero_eq_comp, comp_def]
    fun_prop
  next n ih =>
    simp only [iteratedFDeriv_succ_eq_comp_left, comp_def]
    have := contDiffOn_spatial_fderiv ih
    fun_prop

end EulerCompactSmoothTimeField

-- Merged_BoundedLipschitzFlow
namespace EulerBoundedLipschitzFlow
open EulerPacketExistence

/-!
# An actual global flow for a bounded, uniformly Lipschitz velocity

Existence is the proved global Picard theorem in `EulerPacketExistence`.
Uniqueness gives the two-time composition and inverse identities.  The
bounded velocity and Grönwall estimate will give joint continuity in both
times and the initial point.
-/

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Data where
  velocity : ℝ → E → E
  continuous : Continuous $ uncurry velocity
  lipschitzConstant : ℝ≥0
  lipschitz : ∀ t, LipschitzWith lipschitzConstant $ velocity t

namespace Data

variable {E} [CompleteSpace E] (V : Data E) (s : ℝ)

theorem curve_exists x :
    ∃ α : ℝ → E, α s = x ∧ ∀ t, HasDerivAt α (velocity V t $ α t) t :=
  have ⟨α, ha0, ha⟩ := exists_global_solution (by have := continuous V; fun_prop) (lipschitz V $ ·+s) x
  ⟨(α $ · - s), by simp_all, fun t ↦ by simpa using (ha $ t-s).comp_sub_const t s⟩

def flow t x := (curve_exists V s x).choose t

@[simp] theorem flow_initial x : flow V s s x = x :=
  by grind [flow]

theorem flow_hasDerivAt t x :
    HasDerivAt (flow V s · x) (velocity V t $ flow V s t x) t :=
  (curve_exists V s x).choose_spec.2 t

theorem flow_unique x α
    (ha : ∀ t, HasDerivAt α (velocity V t $ α t) t) (has : α s = x) :
    α = fun t ↦ flow V s t x := by
  apply ODE_solution_unique_univ (t₀ := s) (fun t ↦ (lipschitz V t).lipschitzOnWith)
    (fun t ↦ ⟨ha t, mem_univ _⟩)
    fun t ↦ ⟨flow_hasDerivAt V s t x, mem_univ _⟩
  simp_all

@[simp] theorem flow_inverse t x :
    flow V t s (flow V s t x) = x :=
  (congrFun (flow_unique V t _ _ (flow_hasDerivAt V s · x) rfl) s).symm.trans $ flow_initial V s x

-- Merged_BoundedFlowContinuity
theorem flow_joint_continuous :
    Continuous (fun p : ℝ × (ℝ × E) ↦ flow V p.1 p.2.1 p.2.2) :=
  have hc b z := continuous_iff_continuousAt.2 (flow_hasDerivAt V b · z |>.continuousAt)
  have hg s t x b y := by
    have hr b z (r : ℝ) := (flow_hasDerivAt V b (AffineMap.lineMap s t r) z).scomp r AffineMap.hasDerivAt_lineMap
    simpa using dist_le_of_trajectories_ODE (fun _ ↦ (lipschitzWith_smul _).comp $ lipschitz V _) (by fun_prop) (fun r _ ↦ (hr b y r).hasDerivWithinAt) (by fun_prop) (fun r _ ↦ (hr s x r).hasDerivWithinAt) le_rfl 1 ⟨zero_le_one, le_rfl⟩
  continuous_iff_continuousAt.2 fun p ↦ (((hc _ _).comp continuous_snd.fst).tendsto p).congr_dist $ squeeze_zero (by simp) (fun q ↦ hg ..) $ Continuous.tendsto' (by fun_prop) _ _ $ by simp
def flowHomeomorph (t : ℝ) : E ≃ₜ E where
  toFun := flow V s t
  invFun := flow V t s
  left_inv := flow_inverse V s t
  right_inv := flow_inverse V t s
  continuous_toFun := by have := flow_joint_continuous V; fun_prop
  continuous_invFun := by have := flow_joint_continuous V; fun_prop

variable (t : ℝ) (x : E)
def forward := flow V 0 t x

def backward := flow V t 0 x

@[simp] theorem forward_zero : forward V 0 x = x := flow_initial V 0 x

theorem forward_hasDerivAt :
    HasDerivAt (forward V · x) (velocity V t $ forward V t x) t :=
  flow_hasDerivAt V ..

theorem forward_joint_continuous : Continuous $ uncurry V.forward :=
  V.flow_joint_continuous.comp $ .prodMk_right 0

end Data

-- Merged_FiniteIntervalFlow

/-! Construction of the flow and its continuous inverse from a genuine
bounded continuous velocity on the prescribed finite time interval.
Endpoint extension only defines the auxiliary velocity outside that
interval; all stated ODE identities use the original velocity. -/

variable {E} (T : ℝ) (hT : 0 ≤ T) (u : IccPath T (BoundedContinuousFunction E E)) (K : ℝ≥0) (hLip : ∀ t, LipschitzWith K $ u t)
def ofTimeInterval : Data E where
  velocity t x := u (projIcc 0 T hT t) x
  continuous := by fun_prop
  lipschitzConstant := K
  lipschitz _ := hLip _

end EulerBoundedLipschitzFlow

-- Merged_GraphInvariantFlow
namespace EulerGraphInvariantFlow

/-! A lifted flow tangent to the oscillating graph gives an actual
three-dimensional flow, with inverse and the projected differential
equation. Graph invariance follows from a conserved linear functional. -/

open InnerProductSpace EulerLiftedGradientSpace

variable (k : ℝ) (m : Vector3)
def graphLinear  :=
  (ContinuousLinearMap.id ℝ Vector3).prod $ k • toDual ℝ Vector3 m

@[simp] theorem graphLinear_apply x :
    graphLinear k m x = (x,k*inner ℝ m x) := rfl

def graphConstraint  :=
  snd ℝ Vector3 ℝ - k • (toDual ℝ Vector3 m).comp (fst ℝ Vector3 ℝ)

@[simp] theorem graphConstraint_apply z :
    graphConstraint k m z = z.2-k*inner ℝ m z.1 := rfl

end EulerGraphInvariantFlow

-- Merged_MeanCoefficientFrame
variable (hT : 0 ≤ T)
namespace EulerMeanCoefficients

variable (A : Field)
def adjointField : Field :=
  (adjoint.toContinuousLinearEquiv.toContinuousLinearMap
    : CLEnd $ CLEnd Space).compLeftContinuousBounded Space A

@[simp] theorem adjointField_apply x :
    adjointField A x = (A x).adjoint := rfl

theorem operatorPath_norm_le A :
    ‖operatorPath T A‖ ≤ norm A :=
  (ContinuousMap.norm_le _ $ norm_nonneg A).2 fun t ↦ le_trans (coefficientOperator_norm_le ..) $ A.norm_coe_le_norm t

-- Merged_MeanCoefficientPathJets

variable (A : SmoothCoefficientPath K V) (n : ℕ)

theorem SmoothCoefficientPath.norm_iteratedFDeriv_translation_le C (hC : 0 ≤ C) (hbound : ∀ t x, ‖iteratedFDeriv ℝ n (A t) x‖ ≤ C) a :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath A.field) a‖ ≤ C := by
  refine ContinuousMultilinearMap.opNorm_le_bound hC fun v ↦ (ContinuousMap.norm_le _ $ by positivity).2 fun t ↦ (norm_le $ by positivity).2 fun x ↦ ?_
  have hv := congrArg (· v) $ ((evalCLM ℝ x).comp $ ContinuousMap.evalCLM ℝ t).iteratedFDeriv_comp_left (A.translation_contDiff.contDiffAt (x := a)) $ by simp
  erw [iteratedFDeriv_comp_add_left] at hv
  exact le_of_eq_of_le (congrArg norm hv).symm $ le_trans (ContinuousMultilinearMap.le_opNorm _ v) $ by gcongr; apply hbound

variable (A : BoundedSmoothField (CLEnd Space))

variable (A : SmoothCoefficientPath (Icc 0 T) $ CLEnd Space)
theorem operatorPathTranslation_contDiff :
    ContDiff ℝ ∞ (fun a ↦ operatorPath T $ translateCoefficientPath A.field a) :=
    (operatorPath T).contDiff.comp A.translation_contDiff

theorem norm_iteratedFDeriv_operatorPathTranslation_le {n C} (hC : 0 ≤ C) (hbound : ∀ t x, ‖iteratedFDeriv ℝ n (A t) x‖ ≤ C) a :
    ‖iteratedFDeriv ℝ n (fun b ↦ operatorPath T $ translateCoefficientPath A.field b) a‖ ≤ C :=
  le_trans ((operatorPath T).norm_iteratedFDeriv_comp_left A.translation_contDiff.contDiffAt $ by simp) $ le_trans (mul_le_of_le_one_left (norm_nonneg _) $ opNorm_le_bound _ zero_le_one $ by simpa using operatorPath_norm_le T) $ A.norm_iteratedFDeriv_translation_le n C hC hbound a

end EulerMeanCoefficients

-- Merged_MeanFixedReflection

namespace EulerTransverseFixedEvolution
open EulerTransverseMomentumRegularity EulerTimeWeakDerivative EulerTransverseGramPath EulerTimeH1Reconstruction EulerTransverseFixedStrong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T) (Q Q1 : C(Icc 0 T,CLM U E)) (c : ℝ) (hc : 0 < c) (hQ : ∀ t v, c * norm v ^ 2 ≤ ‖Q t v‖ ^ 2) (S : TimeLp T E →L[ℝ] TimeLp T U)

variable {T} in
/-- The acceleration of a weak coordinate solution `S f`, from the projected equation. -/
def accelerationLp  :=
  (gramSolver hT Q c hc hQ).comp $ (timeMultiplier hT Q).adjoint.comp
    $ ContinuousLinearMap.id ℝ (TimeLp T E)-(2 : ℝ) • (timeMultiplier hT Q1).comp S

def velocityPath  :=
  (valuePart hT).comp S + (derivativePart T hT).comp (accelerationLp hT Q Q1 c hc hQ S)

def classicalAcceleration  :=
  (multiplier $ gramInversePath hc hQ).comp $
    (multiplier $ adjointPath T Q).comp $
      ContinuousLinearMap.id ℝ _ -
        (2 : ℝ) • (multiplier Q1).comp ((velocityPath T hT Q Q1 c hc hQ S).comp $ pathLpOperator hT)

variable {T S Q c} in
theorem accel_eq {g w} (hw : (S g : ℝ → U) =ᵐ[timeMeasure T] w) z (hz : ∀ᵐ t ∂timeMeasure T, gram (extendPath hT Q t) (z t) = (extendPath hT Q t).adjoint (g t - (2 : ℝ) • extendPath hT Q1 t (w t))) :
    accelerationLp hT Q Q1 c hc hQ S g = z :=
  (congrArg (gramSolver hT Q c hc hQ) $ Lp.ext $ by
    filter_upwards [momentum_ae T hT Q _, momentum_ae T hT Q _, timeMultiplier_ae T hT Q z, hz, hw, Lp.coeFn_sub g _, Lp.coeFn_smul (2 : ℝ) $ timeMultiplier hT Q1 _, timeMultiplier_ae T hT Q1 _] with t h1 h2 h3 h4 h5 h6 h7 h8
    erw [h1, h2, h3, h6, Pi.sub_apply, h7, Pi.smul_apply, h8, h5, h4]).trans $ EulerCoerciveProjection.inverse_operator_apply ..

variable (H : C(Icc 0 T,CLEnd E)) (hd : ∀ t, HasDerivWithinAt (extendPath hT Q) (Q1 t) (Icc 0 T) t) (Q2 : C(Icc 0 T,CLM U E)) (hd1 : ∀ t, HasDerivWithinAt (extendPath hT Q1) (Q2 t) (Icc 0 T) t) (hframe : ∀ t, Q2 t = -((H t).comp $ Q t)) (hTpos : 0 < T) (hS : ∀ g, Weak T hT Q Q1 H (S g) g) (f : ContinuousMap (Icc 0 T) E) (t : Icc 0 T)

include hd hd1 hframe hTpos hS
theorem velocityLp_h1 g :
    ∃ v, AbsolutelyContinuousOnInterval v 0 T ∧ (S g : ℝ → U) =ᵐ[timeMeasure T] v ∧
      ∀ᵐ t ∂timeMeasure T, HasDerivAt v (accelerationLp hT Q Q1 c hc hQ S g t) t :=
  (weak_derivative_eq_primitive_add_constant T hTpos _ _ fun v hv ↦ by
    specialize hS g v hv
    simp_all [↓primitiveTimeLp_productDerivative, momentum, momentumForcing, inner_add_left, inner_sub_left, adjoint_inner_left, productDerivative, inner_add_right]
    linarith).elim fun _ hc' ↦ (rep_core T hT hc').elim fun h1 h ↦ (strong_of_ac T hT Q _ H c hc hQ hd hd1 hframe _ g _ rfl _ h1 h.1 h.2).elim fun hv h ↦ ⟨_, hv, h.1, accel_eq hT _ hc hQ h.1 _ h.2.2 ▸ h.2.1⟩

theorem velocityPath_hasDerivWithinAt :
    HasDerivWithinAt (extendPath hT $ velocityPath T hT Q Q1 c hc hQ S $ pathLp hT f)
      (classicalAcceleration T hT Q Q1 c hc hQ S f t) (Icc 0 T) t :=
  have ⟨v,hv,hrep,hder⟩ := velocityLp_h1 T hT Q _ c hc hQ S H hd _ hd1 hframe hTpos hS $ pathLp hT f
  ((integral_hasDerivWithinAt T hT _ t).add_const $ velocityPath T hT Q Q1 c hc hQ S (pathLp hT f) ⟨0, le_rfl, hT⟩).congr_of_mem (fun r hr ↦ by simp [extendPath, velocityPath, derivativePart, accel_eq hT Q1 hc hQ hrep (pathLp hT $ classicalAcceleration T hT Q Q1 c hc hQ S f) $ by filter_upwards [pathLp_ae T hT $ classicalAcceleration T hT Q Q1 c hc hQ S f, pathLp_ae T hT f, ae_restrict_mem measurableSet_Icc] with r h1 h2 hm; simp only [*, ← reconstruction_eq_path T hTpos _ _ v hv hrep hder ⟨r, hm⟩, extendPath, projIcc_of_mem]; exact gram_inverse_apply hc (hQ _) _, ← EulerTimeContinuousPrimitive.initialPrimitive_pathLp, EulerInitialTimePrimitive.initialRealPrimitive, valuePart]; abel) t.2

omit hS in
/-- The initial velocity of a full-space (Robin) solution. -/
theorem velocityPath_initial B0 (hS : ∀ g v, ⟪transportedOperator (productDerivative hT Q Q1) (meanOperator (primitiveTimeLp hT) (initialTrace hT) (timeMultiplier hT H) B0) (S g), v⟫ = -⟪g, primitiveTimeLp hT $ productDerivative hT Q Q1 v⟫) g :
    velocityPath T hT Q Q1 c hc hQ S g ⟨0, le_rfl, hT⟩ = gramInverse hc (hQ ⟨0, le_rfl, hT⟩)
      ((Q ⟨0, le_rfl, hT⟩).adjoint (B0 $ initialTrace hT $ productDerivative hT Q Q1 $ S g) - (Q ⟨0, le_rfl, hT⟩).adjoint (Q1 ⟨0, le_rfl, hT⟩ $ realPrimitive T (S g) 0)) :=
  (fun hc' ↦ (rep_core T hT (c := _ - initialTrace hT _) hc').elim fun h1 h ↦ (strong_of_ac T hT Q _ H c hc hQ hd hd1 hframe _ g _ rfl _ h1 h.1 h.2).elim fun hvel h ↦ (reconstruction_eq_path T hTpos _ _ _ hvel h.1 (accel_eq hT _ hc hQ h.1 _ h.2.2 ▸ h.2.1) _).trans $ by simp [extendPath]; congr; apply add_sub_cancel) $ ext_inner_right ℝ fun w ↦ by
    specialize hS g w
    simp_all [transportedOperator_inner, meanOperator_inner, primitiveTimeLp_productDerivative (u := w), initialTrace_productDerivative]
    simp_all [eq_sub_of_add_eq $ primitive_inner_identity .., productDerivative, inner_add_right, momentum, momentumForcing, inner_add_left, inner_sub_left, adjoint_inner_left, constantField_inner]
    linarith
end EulerTransverseFixedEvolution

namespace EulerMeanFixedSpaceInverse
open EulerTransverseFixedSpaceInverse EulerTimeH1FrameTransport

variable (F F1 H : C(Icc 0 T, CLEnd L2)) (M0 A : CLEnd L2) (L : ℝ)

variable {T} in
def fixedMeanDerivative  :=
  productDerivative hT (solenoidalFrame F) $ solenoidalFrame F1

def fixedMeanPrimitive  :=
  (primitiveTimeLp hT).comp $ fixedMeanDerivative hT F F1

variable {T} in
/-- The mean problem is the fixed-space problem on all of `TimeLp T solenoidalSpace` with Robin term `M0 + L • A`. -/
def fixedMeanOperator := transportedOperator (fixedMeanDerivative hT F F1) $ meanOperator (primitiveTimeLp hT) (initialTrace hT) (timeMultiplier hT H) $ M0 + L • A

variable (FInv : IccPath T (CLEnd L2)) (hInv : ∀ t x, FInv t (F t x) = x) (hF : IccPath.HasDerivative hT F F1)

abbrev fixedMeanCoercivity := fixedCoercivity T (solenoidalFrame F) (solenoidalFrame F1) $ meanFrameCoercivity T FInv

variable (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B) (hFInv0 : FInv ⟨0, le_rfl, hT⟩ = .id ℝ L2) (hH : ∀ t z, ⟪H t z, z⟫ ≤ K*norm z^2) (hboundary : ∀ z ∈ solenoidalSpace, -B*norm z^2 ≤ ⟪M0 z, z⟫+L*⟪A z, z⟫) (hsmall : K*(T^2/2)+B*T ≤ 1/2)

include hInv hF
theorem fixedMean_lower v : (transportCost (solenoidalFrame F) (solenoidalFrame F1) $ meanFrameCoercivity T FInv)⁻¹ ^ 2 * norm v ^ 2 ≤ ‖fixedMeanDerivative hT F F1 v‖ ^ 2 :=
  prodDeriv_sq_lower T hT _ _ _ (meanFrameCoercivity_pos T FInv) (solenoidalFrame_lower T FInv F hInv) (solenoidalFrame_hasDerivWithinAt _ hF) v

include hFInv0 hboundary
variable {T hT F F1 M0 A L FInv B} in
theorem fixedMean_boundary v : let z := initialTrace hT $ fixedMeanDerivative hT F F1 v;
    -B * norm z ^ 2 ≤ ⟪(M0 + L • A) z, z⟫ := by
  simpa [inner_add_left, real_inner_smul_left] using hboundary _ $ symm (initialTrace_productDerivative T hT _ _ (solenoidalFrame_hasDerivWithinAt _ hF) v) ▸ by simp [solenoidalFrame, show ∀ x, F ⟨0, le_rfl, hT⟩ x = x by simpa [hFInv0] using hInv ⟨0, le_rfl, hT⟩]

include hK hB hH hsmall

def fixedMeanSolver  :=
  fixedSolver T hT (fixedMeanDerivative hT F F1) _ _ (pow_pos (inv_pos.2 $ by have := meanFrameCoercivity_pos T FInv; unfold transportCost; positivity) 2) (fixedMean_lower T hT F _ FInv hInv hF) (robin_form T hT H K hK hH _ B hB hsmall $ fixedMean_boundary hInv hF hFInv0 hboundary ·)

set_option maxRecDepth 1000 in
theorem fixedMeanSolver_full g v : ⟪transportedOperator (productDerivative hT (solenoidalFrame F) $ solenoidalFrame F1) (meanOperator (primitiveTimeLp hT) (initialTrace hT) (timeMultiplier hT H) $ M0 + L • A) (fixedMeanSolver T hT F F1 H M0 A L FInv hInv hF K B hK hB hFInv0 hH hboundary hsmall g), v⟫ =
    -⟪g, primitiveTimeLp hT $ productDerivative hT (solenoidalFrame F) (solenoidalFrame F1) v⟫ :=
  fixedSolver_weak ..
end EulerMeanFixedSpaceInverse

namespace EulerMeanTimeTranslation
variable (a : Space)
def solenoidalTranslation : LIsom solenoidalSpace solenoidalSpace where
  toLinearMap := ((translation a).toLinearMap.comp solenoidalSpace.subtype).codRestrict
    solenoidalSpace (translation_solenoidal_mem a ·.property)
  norm_map' u := (translation a).norm_map (u : L2)

theorem solenoidalTranslation_add b u :
    solenoidalTranslation a (solenoidalTranslation b u) = solenoidalTranslation (a+b) u :=
  Subtype.ext $ translation_add ..

@[simp] theorem solenoidalTranslation_zero u :
    solenoidalTranslation 0 u = u := Subtype.ext $ translation_zero _

/-- Strong continuity is proved for every ordinary L² equivalence class. -/
theorem translation_continuous (u : L2) : Continuous (translation · u) :=
  continuous_const.compMeasurePreservingLp (ContinuousMap.continuous_of_continuous_uncurry ContinuousMap.addRight
    $ continuous_snd.add continuous_fst)
    (measurePreserving_add_right volume ·) $ by norm_num

def timeTranslation : LIsom (TimeLp T L2) (TimeLp T L2) :=
  timeLiftIsometry T $ translation a

def timeSolenoidalTranslation :
    LIsom (TimeLp T solenoidalSpace) (TimeLp T solenoidalSpace) :=
  timeLiftIsometry T $ solenoidalTranslation a

theorem timeMult_cov {V W} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] T hT (σ : LIsom V V) (τ : LIsom W W) {G G' : IccPath T $ CLM V W}
    (hG : ∀ t u, G' t (σ u) = τ (G t u)) u :
    timeMultiplier hT G' (timeLiftIsometry T σ u) =
      timeLiftIsometry T τ (timeMultiplier hT G u) := by
  ext1
  filter_upwards [timeMultiplier_ae T hT G' _, timeLift_ae T σ.toContinuousLinearMap u,
    timeLift_ae T τ.toContinuousLinearMap _, timeMultiplier_ae T hT G u] with t h1 h2 h3 h4
  erw [h1, h2, h3, h4]
  apply hG

end EulerMeanTimeTranslation
open EulerMeanTimeTranslation

namespace EulerMeanOperatorTranslation

variable (a : Space) (A : CLEnd L2)
def translateOperator : CLEnd L2 :=
  (translation a).toContinuousLinearMap.comp
    $ A.comp (translation $ -a).toContinuousLinearMap

variable (u : L2)
@[simp] theorem translateOperator_apply :
    translateOperator a A u = translation a (A $ translation (-a) u) := rfl

theorem translateOperator_translation :
    translateOperator a A (translation a u) = translation a (A u) := by
  simp [translateOperator, translation_add]

variable {T} in
def translatePath (F : IccPath T $ CLEnd L2) :
    IccPath T (CLEnd L2) :=
  ⟨fun t ↦ translateOperator a $ F t,
    by unfold translateOperator; fun_prop⟩

open EulerMeanCoefficients EulerMeanBoundary
theorem translateOperator_multiplier A :
    translateOperator a (multiplier A) = multiplier (translated A a) := by
  ext1 u
  simp [multiplier_translation, translation_add]

theorem translatePath_operatorPath A a :
    translatePath a (operatorPath T A) = operatorPath T (translateCoefficientPath A a) :=
  ContinuousMap.ext (translateOperator_multiplier a $ A ·)

theorem translateOperator_boundary χ :
    translateOperator a (boundaryOperator χ) = boundaryOperator (χ.translate a) := by
  ext1 u
  simpa [translation_add, boundaryOperator, mixedBoundaryOperator] using mixedBoundaryOperator_covariant (Homeomorph.addRight a)
    (contDiff_id.add contDiff_const) (contDiff_id.add contDiff_const)
    (measurePreserving_add_right volume a) (measurePreserving_add_right _ _)
    1 { translation a with
      invFun := translation (-a)
      left_inv u := by simp [translation_add]
      right_inv u := by simp [translation_add] } (translation_ae a) (translation_ae _)
    (by simp [fderiv_comp_add_right])
    (by simp [fderiv_comp_add_right, Homeomorph.addRight_symm])
    χ χ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) $ translation (-a) u
end EulerMeanOperatorTranslation
open EulerMeanOperatorTranslation

namespace EulerMeanCoordinatePath

/-- Spatial translation of continuous solenoidal coordinate paths. -/
def coordinatePathTranslation a  :=
  (solenoidalTranslation a).toContinuousLinearMap.compLeftContinuous ℝ $ EvolutionInterval T

end EulerMeanCoordinatePath

namespace EulerMeanTimeContinuousTranslation
def pathTranslation (a : Space) :
    CLEnd (IccPath T L2) :=
  (translation a).toContinuousLinearMap.compLeftContinuous ℝ $ EvolutionInterval T

theorem pathTranslation_evaluation_contDiff p {n} (hp : ContDiff ℝ n (pathTranslation T · p)) t :
    ContDiff ℝ n (translation · (p t)) := by
  exact (ContinuousMap.evalCLM ℝ t).contDiff.comp hp

theorem pathLpOperator_norm_sqrt {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    T hT : ‖pathLpOperator (E := E) (T := T) hT‖ ≤ √T :=
  opNorm_le_bound _ (sqrt_nonneg T) fun f ↦ le_of_le_of_eq (Lp.norm_le_of_ae_bound (norm_nonneg f) $ (pathLp_ae T hT f).mono fun t ht ↦ ht ▸ extendPath_norm_le ..) $ by simp [measureUnivNNReal, timeMeasure, hT, sqrt_eq_rpow, ENNReal.coe_toNNReal_eq_toReal]

end EulerMeanTimeContinuousTranslation

namespace EulerMeanFixedSymmetry
open EulerCoerciveProjection EulerMeanFixedSpaceInverse

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [InnerProductSpace ℝ W] [CompleteSpace V] [CompleteSpace W] (U : LIsom V V) (hsurj : Surjective U) (Z : LIsom W W)
include hsurj

theorem adjoint_intertwine
    (J J' : CLM V W) (hJ : ∀ v, J' (U v) = Z (J v)) f :
    adjoint J' (Z f) = U (adjoint J f) :=
  ext_inner_right ℝ $ hsurj.forall.2 fun v ↦ by simp [adjoint_inner_left, hJ]

theorem coerciveInverse_intertwine
    O O' (J J' : CLM V W) c hc
    hO hO'
    (hOp : ∀ v, O' (U v) = U (O v)) (hJ : ∀ v, J' (U v) = Z (J v)) f :
    coerciveInverse (T := O') c hc hO' (-adjoint J' (Z f)) =
      U (coerciveInverse (T := O) c hc hO $ -adjoint J f) := by
  apply (coerciveEquiv c hc hO').injective
  simp [hOp, adjoint_intertwine U hsurj Z J J' hJ]

omit hsurj
variable (τ : LIsom L2 L2) (taus : LIsom solenoidalSpace solenoidalSpace)
  (htaus : ∀ v, (taus v : L2) = τ v)
  (F F1 H F' F1' H' : IccPath T (CLEnd L2)) (M0 A M0' A' : CLEnd L2) (L : ℝ)
  (hF : ∀ t u, F' t (τ u) = τ (F t u))
  (hF1 : ∀ t u, F1' t (τ u) = τ (F1 t u))
  (hH : ∀ t u, H' t (τ u) = τ (H t u))
  (hM : ∀ u, (M0' + L • A') (τ u) = τ ((M0 + L • A) u))

include htaus hF hF1
variable {T hT τ taus F F1 F' F1'} in
theorem fixedMeanDerivative_cov u :
    fixedMeanDerivative hT F' F1' (timeLiftIsometry T taus u) =
      timeLiftIsometry T τ (fixedMeanDerivative hT F F1 u) :=
  (congrArg₂ (·+·)
    ((congrArg (timeMultiplier hT $ solenoidalFrame _)
      $ primitiveTimeLp_timeLift T hT taus.toContinuousLinearMap u).trans
      $ timeMult_cov T hT taus τ (by simp [solenoidalFrame, htaus, hF1]) _)
    $ timeMult_cov T hT taus τ (by simp [solenoidalFrame, htaus, hF]) u).trans (map_add ..).symm

variable {T F F1 F' F1'} in
theorem fixedMeanPrimitive_cov u :
    fixedMeanPrimitive T hT F' F1' (timeLiftIsometry T taus u) =
      timeLiftIsometry T τ (fixedMeanPrimitive T hT F F1 u) :=
  (congrArg (primitiveTimeLp hT) $ fixedMeanDerivative_cov htaus hF hF1 u).trans
    $ primitiveTimeLp_timeLift ..

include hH hM
variable {F1 F' F1' H' M0' A'} in
theorem fixedMeanOperator_cov (hsurj : Surjective $ timeLiftIsometry T taus)
    u :
    fixedMeanOperator hT F' F1' H' M0' A' L (timeLiftIsometry T taus u) =
      timeLiftIsometry T taus (fixedMeanOperator hT F F1 H M0 A L u) := by
  have hP x : primitiveTimeLp hT (timeLiftIsometry T τ x) = timeLiftIsometry T τ (primitiveTimeLp hT x) := primitiveTimeLp_timeLift ..
  have hR x : initialTrace hT (timeLiftIsometry T τ x) = τ (initialTrace hT x) := initialTrace_timeLift ..
  refine ext_inner_right ℝ $ hsurj.forall.2 fun v ↦ ?_
  simp only [fixedMeanOperator, transportedOperator_inner, meanOperator_inner, fixedMeanDerivative_cov htaus hF hF1, hP, hR, timeMult_cov T hT τ τ hH, hM, LinearIsometry.inner_map_map]
end EulerMeanFixedSymmetry

namespace EulerMeanFixedTranslation
open EulerMeanFixedSpaceInverse EulerMeanFixedSymmetry

variable (a : Space) (F F1 H : IccPath T (CLEnd L2)) (M0 A : CLEnd L2) (L : ℝ)

def translatedMeanPrimitive : TimeLp T solenoidalSpace →L[ℝ] TimeLp T L2 :=
  fixedMeanPrimitive T hT (translatePath a F) $ translatePath a F1

theorem timeSolenoidalTranslation_neg_cancel v :
    timeSolenoidalTranslation T a (timeSolenoidalTranslation T (-a) v) = v := by
  ext1
  filter_upwards [timeLift_ae T (solenoidalTranslation a).toContinuousLinearMap _,
    timeLift_ae T (solenoidalTranslation $ -a).toContinuousLinearMap v] with t ha hb
  exact (ha.trans $ congrArg _ hb).trans $ by simp [solenoidalTranslation_add]

variable {F F1 H M0 A} in
theorem translatedMeanOperator_coercive c
    (hcoercive : ∀ v, c*norm v^2 ≤ ⟪fixedMeanOperator hT F F1 H M0 A L v,v⟫)
    v :
    c*norm v^2 ≤ ⟪fixedMeanOperator hT (translatePath a F) (translatePath a F1)
      (translatePath a H) (translateOperator a M0) (translateOperator a A) L v, v⟫ :=
  timeSolenoidalTranslation_neg_cancel T a v ▸ (le_of_eq_of_le (by simp) $ le_of_le_of_eq (hcoercive _) $ (LinearIsometry.inner_map_map ..).symm.trans (congrArg (⟪·, _⟫) $ fixedMeanOperator_cov T hT _ _ (congrFun rfl) F H M0 A L (translateOperator_translation a $ F ·) (translateOperator_translation a $ F1 ·) (translateOperator_translation a $ H ·) (by simp [translation_add]) (⟨_, timeSolenoidalTranslation_neg_cancel T a ·⟩) _).symm)

end EulerMeanFixedTranslation

namespace EulerMeanTimeReflection
def solenoidalReflection : LIsom solenoidalSpace solenoidalSpace where
  toLinearMap := (reflection.toLinearMap.comp solenoidalSpace.subtype).codRestrict
    solenoidalSpace (reflection_solenoidal_mem ·.property)
  norm_map' u := reflection.norm_map u

def timeSolenoidalReflection  :=
  timeLiftIsometry T solenoidalReflection

variable (u : TimeLp T solenoidalSpace)
theorem timeSolenoidalReflection_ae :
    timeSolenoidalReflection T u =ᵐ[timeMeasure T] fun t ↦ solenoidalReflection $ u t :=
  timeLift_ae ..

@[simp] theorem timeSolenoidalReflection_involutive :
    timeSolenoidalReflection T (timeSolenoidalReflection T u) = u := by
  ext1
  filter_upwards [timeSolenoidalReflection_ae T $ timeSolenoidalReflection T u,
    timeSolenoidalReflection_ae T u]
  intros
  simp_all
  exact Subtype.ext $ reflection_involutive _
end EulerMeanTimeReflection

theorem EulerMeanVariationalInverse.solenoidalFrame_norm_le F :
    ‖solenoidalFrame (T := T) F‖ ≤ norm F :=
  (ContinuousMap.norm_le _ $ norm_nonneg F).2 fun t ↦ opNorm_le_bound _ (norm_nonneg F) ((F t).le_of_opNorm_le (F.norm_coe_le_norm t) ·)

-- Merged_MeanGramTranslation

namespace EulerMeanGramTranslation

theorem translatedFrame_lower {F c}
    (hF : ∀ t v, c*norm v^2 ≤ ‖solenoidalFrame (T := T) F t v‖^2)
    a t v :
    c*norm v^2 ≤ ‖solenoidalFrame (translatePath a F) t v‖^2 :=
  by simpa [solenoidalFrame, translatePath] using hF t ⟨_, translation_solenoidal_mem (-a) v.2⟩

def meanAcceleration F F₁
    c hc hF
    v f  :=
  gramSolver hT (solenoidalFrame F) c hc hF
    $ (timeMultiplier hT $ solenoidalFrame F).adjoint
      $ f-(2 : ℝ) • timeMultiplier hT (solenoidalFrame F₁) v

end EulerMeanGramTranslation
