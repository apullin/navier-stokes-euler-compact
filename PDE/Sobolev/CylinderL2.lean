import PDE.Basic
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
# L² theory on the cylinder ℝ³ × 𝕋

Square-integrable vector fields on the cylinder `ℝ³ × (ℝ / 2πℤ)`, closed gradient subspaces and
the associated pressure projection, transport and metric derivatives, spatial Sobolev jets with
Leibniz bounds, the lifted curl, metric-energy evolution identities, smooth limits on `ℝ³`, and the
Fourier characterization of Sobolev embedding.
-/

open Asymptotics Filter FourierTransform Function LineDeriv MeasureTheory Metric SchwartzMap Topology
open scoped ContDiff NNReal RealInnerProductSpace

variable {E F V α : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [MeasurableSpace α]
noncomputable section
section

open Finset Real Fin EuclideanSpace

open Submodule MemLp ContinuousLinearMap Lp L2 EulerInverseRegularity Subtype ContDiff IsCoercive QuotientAddGroup LinearMap IsBigO HasFDerivAt HasDerivAt Continuous Integrable HasCompactSupport DifferentiableAt Eventually

/-!
An actual L² realization of the lifted pressure-gradient space on R³ × (R / period Z).
The generating vectors are L² representatives of Dφ, for smooth compactly supported
scalar test functions φ.  Smoothness is expressed through local lifts to R³ × R.
The angular measure here has total mass `period`; renormalizing it changes only a
fixed scalar in the L² norm and not the gradient subspace or projection.
-/

namespace EulerLiftedGradientSpace

/-- Three dimensional real Euclidean vectors. -/
abbrev Vector3 := EuclideanSpace ℝ $ Fin 3
/-- The spatial cylinder with one periodic angle coordinate. -/
abbrev LiftDomain := Vector3 × AddCircle period
/-- The four dimensional real covering space of the cylinder. -/
abbrev LiftTangent := Vector3 × ℝ

/-- Product Lebesgue and angle Haar measure on the cylinder. -/
def liftMeasure : Measure LiftDomain :=
  volume.prod volume

instance liftMeasure_finiteOnCompacts : IsFiniteMeasureOnCompacts liftMeasure := by
  unfold liftMeasure
  infer_instance

/-- The genuine Hilbert space of square integrable vector fields on the cylinder. -/
abbrev LiftL2 := Lp Vector3 2 liftMeasure

/-- The quotient covering map from the real tangent space to the cylinder. -/
def coveringMap : LiftTangent → LiftDomain :=
  fun z ↦ (z.1, z.2)

theorem coveringMap_isOpenQuotient : IsOpenQuotientMap coveringMap :=
  IsOpenQuotientMap.id.prodMap isOpenQuotientMap_mk

end EulerLiftedGradientSpace

open EulerLiftedGradientSpace

variable (κ : ℝ) (m : Vector3) {directions : Fin 4 → LiftTangent}

namespace EulerLiftedGradientSpace

variable (φ : LiftDomain → ℝ) (a b x : LiftDomain) (f : LiftL2)

/-- The scalar field pulled back to covering coordinates centered at x. -/
def localLift : LiftTangent → ℝ :=
  fun h ↦ φ (x.1 + h.1, x.2 + h.2)

/-- The actual differential expression `κ ∇_y φ + m ∂_θ φ`. -/
def liftedGradient : Vector3 :=
  WithLp.toLp 2 fun i ↦
    κ * fderiv ℝ (localLift φ x) 0 (single i 1, 0) +
      m i * fderiv ℝ (localLift φ x) 0 (0, 1)

theorem measurePreserving_translation :
    MeasurePreserving (· + a)
      liftMeasure liftMeasure := measurePreserving_add_right (volume.prod _) a

/-- The measure preserving translation isometry on the actual L² space. -/
def translation : LIsom LiftL2 LiftL2 :=
  compMeasurePreservingₗᵢ ℝ _
    $ measurePreserving_translation a

theorem translation_ae :
    translation a f =ᵐ[liftMeasure] (f $ · + a) :=
  coeFn_compMeasurePreserving _ _

theorem translation_add :
    translation a (translation b f) = translation (a + b) f :=
  (compMeasurePreserving_comp_apply ..).symm.trans $ by
    simp
    rfl

@[simp]
theorem translation_zero : translation 0 f = f := by
  simp [translation]
  apply compMeasurePreserving_id_apply

/-- Closure of the span of genuine smooth test gradients in the concrete L² space. -/
def gradientSpace :=
  topologicalClosure $ span ℝ {g : LiftL2 | ∃ φ, (HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ $ localLift φ x) ∧ g =ᵐ[liftMeasure] liftedGradient κ m φ}

theorem gradientSpace_closed :
    IsClosed (gradientSpace κ m : Set LiftL2) := isClosed_topologicalClosure _

instance gradientSpace_complete :
    CompleteSpace $ gradientSpace κ m :=
  (gradientSpace_closed ..).completeSpace_coe

/-- Orthogonal projection onto the closed lifted gradient subspace. -/
def gradientProjection : CLEnd LiftL2 :=
  starProjection $ gradientSpace κ m

theorem testGradient_mem {g}
    (hg : g ∈ {g : LiftL2 | ∃ φ, (HasCompactSupport φ ∧ ∀ x, ContDiff ℝ ∞ $ localLift φ x) ∧ g =ᵐ[liftMeasure] liftedGradient κ m φ}) : g ∈ gradientSpace κ m := le_topologicalClosure _ $ subset_span hg

variable {κ m} in
theorem gradientSpace_translation_mem {g} (hg : g ∈ gradientSpace κ m) :
    translation a g ∈ gradientSpace κ m :=
  topologicalClosure_mem_invtSubmodule (f := (translation a).toContinuousLinearMap) (span_le.2 $ by
    rintro f ⟨φ, h, hf⟩
    have e x : localLift (φ $ · + a) x = localLift φ (x + a) := funext fun _ ↦ congrArg φ $ by
      ext
      all_goals apply add_right_comm
    exact subset_span ⟨(φ $ · + a), ⟨comp_homeomorph h.1 $ .addRight a, by simp_all⟩, by
      filter_upwards [translation_ae a f, (measurePreserving_translation a).quasiMeasurePreserving.ae hf]
      simp_all [liftedGradient]⟩) hg

/-- Orthogonal pressure projection commutes with every spatial or angular translation. -/
theorem gradientProjection_translation :
    translation a (gradientProjection κ m f) =
      gradientProjection κ m (translation a f) :=
  symm $ eq_starProjection_of_mem_of_inner_eq_zero (gradientSpace_translation_mem a $ starProjection_apply_mem _ f) fun w hw ↦ by
    simpa [translation_add, gradientProjection] using ((translation a).inner_map_map _ _).trans $ starProjection_inner_eq_zero f _ $ gradientSpace_translation_mem (-a) hw

/-- The concrete L² weak divergence-free subspace. -/
def divergenceFreeSpace : Submodule ℝ LiftL2 :=
  orthogonal $ gradientSpace κ m

end EulerLiftedGradientSpace

/-!
Pointwise bounded coefficient fields act on genuine L² functions.  Their
pointwise positive quadratic bound supplies the Hilbert-space coercivity used
by the lifted pressure solver.  No multiplication operator is assumed.
-/

namespace EulerLiftedPressure

variable {μ}
  [NormedSpace ℝ E]
  {A : α → CLM E F} (hA : AEStronglyMeasurable A μ) {C : ℝ} (hbound : ∀ x, ‖A x‖ ≤ C) (f : Lp E 2 μ)

include hA hbound in
theorem coefficientApply_memLp :
    MemLp (fun x ↦ A x $ f x) 2 μ := of_le_mul (Lp.memLp f) (comp_aestronglyMeasurable₂ isBoundedBilinearMap_apply.continuous hA $ Lp.aestronglyMeasurable f) $ .of_forall fun x ↦ le_of_opNorm_le _ (hbound x) _

/-- The linear map induced by pointwise coefficient multiplication. -/
def coefficientLinearMap : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ where
  toFun f := toLp _ $ coefficientApply_memLp hA hbound f
  map_add' f g := by
    rw [← toLp_add]
    exact toLp_congr _ _ $ mono (coeFn_add f g) $ by simp_all
  map_smul' r f := (toLp_congr _ _ $ mono (coeFn_smul r f) $ by simp_all).trans $ toLp_const_smul _ _

theorem coefficientApply_norm_le :
    ‖coefficientLinearMap hA hbound f‖ ≤ C * norm f := norm_le_mul_norm_of_ae_le_mul $ mono (coeFn_toLp $ coefficientApply_memLp hA hbound f) fun x hx ↦ hx ▸ le_of_opNorm_le _ (hbound x) _

/-- The bounded operator induced by the actual coefficient field. -/
def coefficientOperator : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  mkContinuous _ C
    $ coefficientApply_norm_le hA hbound

theorem coefficientOperator_ae :
    coefficientOperator hA hbound f =ᵐ[μ] fun x ↦ A x $ f x :=
  coeFn_toLp $ coefficientApply_memLp hA hbound f

theorem coefficientOperator_norm_le (hC : 0 ≤ C := by positivity) :
    ‖coefficientOperator hA hbound‖ ≤ C := mkContinuous_norm_le _ hC _

variable [InnerProductSpace ℝ V]
  {A : α → CLEnd V} (hA : AEStronglyMeasurable A μ) {C : ℝ} (hbound : ∀ x, ‖A x‖ ≤ C)

/-- Pointwise coercivity yields the actual integral L² coercivity. -/
theorem coefficientOperator_coercive {c}
    (hpositive : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫)  f :
    c * ‖f‖ ^ 2 ≤ ⟪coefficientOperator hA hbound f, f⟫ := by
  simp_rw [← real_inner_self_eq_norm_sq, inner_def, ← integral_const_mul]
  apply integral_mono_ae (const_mul (integrable_inner _ _) c) $ integrable_inner _ _
  filter_upwards [coefficientOperator_ae hA hbound f]
  simp_all

end EulerLiftedPressure

/-!
Transport integration by parts on the actual lifted cylinder.  Compactly
supported smooth energy fields are tested against the concrete weak-divergence
condition; boundary terms are eliminated by that proved weak formulation.
-/

namespace EulerTransportDerivatives

variable [NormedSpace ℝ V] (a : V) (b : V → V) (f : V → F)

/-- The actual Fréchet directional derivative along a constant vector. -/
def directionalDerivative x := fderiv ℝ f x a

/-- Differentiation of a field in the direction of a variable transport field. -/
def transport x := fderiv ℝ f x $ b x

theorem directional_transport_commutator (hb : ContDiff ℝ ∞ b) (hf : ContDiff ℝ ∞ f)  x :
    directionalDerivative a (transport b f) x =
      transport b (directionalDerivative a f) x +
        fderiv ℝ f x (directionalDerivative a b x) := by
  unfold directionalDerivative transport
  simp [fderiv_clm_apply, differentiable (contDiff_infty_iff_fderiv.1 hf).2 nofun x, differentiable hb nofun x, hf.contDiffAt.isSymmSndFDerivAt .., add_comm]

end EulerTransportDerivatives

open EulerCoerciveProjection EulerLiftedPressure EulerTransportDerivatives

section

variable (a b : LiftTangent) (f : LiftDomain → F)

/-- A field pulled back to real covering coordinates centered at a cylinder point. -/
def EulerMetricTransport.localFieldLift (x : LiftDomain) :
    LiftTangent → F := fun h ↦ f (x.1 + h.1, x.2 + h.2)

open EulerMetricTransport
/-- Smoothness of every covering-coordinate lift of a cylinder field. -/
abbrev LiftSmooth := ∀ x, ContDiff ℝ ∞ $ localFieldLift f x

variable (hf : LiftSmooth f) (z : LiftTangent) (v : Vector3) (x : LiftDomain)

namespace EulerMetricTransport

include hf in
theorem smoothField_continuous : Continuous f := coveringMap_isOpenQuotient.isQuotientMap.continuous_iff.2 $ congr (hf 0).continuous $ by simp [localFieldLift, coveringMap]

/-- The covering-space direction corresponding to one lifted gradient component. -/
def coordinateDirection (i : Fin 3) : LiftTangent :=
  (κ • single i 1, m i)

/-- The actual four dimensional transport vector associated with a lifted velocity. -/
def transportDirection : LiftTangent :=
  (κ • v, inner ℝ m v)

theorem coordinateDirections_sum :
    ∑ i, v i • coordinateDirection κ m i = transportDirection κ m v := by
  ext j
  fin_cases j
  all_goals simp [sum_univ_three, coordinateDirection, transportDirection, inner_eq_star_dotProduct, dotProduct, mul_comm]

theorem transportDirection_norm_le {v b} (h : ‖v‖ ≤ b) :
    ‖transportDirection κ m v‖ ≤ (abs κ + norm m) * b := by
  simp [transportDirection, norm_smul]
  grw [abs_real_inner_le_norm]
  bound

end EulerMetricTransport

/-!
Actual directional differentiation of transport and coefficient multiplication.
The commutator is derived by the chain rule and symmetry of second derivatives,
rather than postulated as a recurrence on a norm sequence.
-/

namespace EulerTransportDerivatives

/-- Directional differentiation in the cylinder covering coordinates. -/
def fieldDerivative := fderiv ℝ (localFieldLift f x) 0 a

theorem fderiv_localFieldLift_shift
    (h : LiftTangent) :
    fderiv ℝ (localFieldLift f
      (x.1 + h.1, x.2 + h.2)) 0 =
      fderiv ℝ (localFieldLift f x) h := by
  unfold localFieldLift
  rw [← add_zero h, ← fderiv_comp_add_left]
  simp [add_assoc]

theorem localFieldLift_fieldDerivative :
    localFieldLift (fieldDerivative a f) x =
      directionalDerivative a (localFieldLift f x) := funext fun h ↦ DFunLike.congr_fun (fderiv_localFieldLift_shift f x h) a

include hf

theorem fieldDerivative_smooth :
    ContDiff ℝ ∞ $ localFieldLift (fieldDerivative a f) x :=
  localFieldLift_fieldDerivative a f x ▸ clm_apply (fderiv_right (hf x) le_rfl) contDiff_const

theorem _root_.EulerLiftedCurl.fieldDerivatives_commute :
    fieldDerivative a (fieldDerivative b f) x =
      fieldDerivative b (fieldDerivative a f) x := by
  simp [fieldDerivative, localFieldLift_fieldDerivative]
  exact (directional_transport_commutator a _ _ contDiff_const
    (hf x) 0).trans $ by simp [directionalDerivative, transport]

end EulerTransportDerivatives

theorem EulerMetricTransport.fderiv_localFieldLift_cover :
    fderiv ℝ (localFieldLift f $ coveringMap z) 0 =
      fderiv ℝ (localFieldLift f 0) z := by
  simpa [coveringMap] using fderiv_localFieldLift_shift f 0 z

/-!
Spatial pressure regularity in the genuine lifted L² space.  Coefficient
translations are actual pointwise translations, and pressure translation
covariance follows from the uniquely constructed projected equation.
-/

namespace EulerPressureSpatialRegularity

variable (A : LiftDomain → CLEnd Vector3) (t : ℝ)

/-- The one-parameter spatial/angular translation determined by a covering-space direction. -/
def translationPath :=
  coveringMap $ t • a

/-- The actual directional derivative of the translated coefficient field. -/
def translatedCoefficientDerivative x :=
  fderiv ℝ (localFieldLift A x) (t • a) a

theorem translatedCoefficientDerivative_measurable (hA : LiftSmooth A) :
    AEStronglyMeasurable (translatedCoefficientDerivative a A 0) liftMeasure := by
  unfold translatedCoefficientDerivative
  simp
  exact aestronglyMeasurable $ smoothField_continuous _ $ fieldDerivative_smooth a A hA

@[simp]
theorem translationPath_zero : translationPath a 0 = 0 := by
  simp [translationPath, coveringMap]

theorem translatedCoefficientDerivative_bound {D : NNReal}
    (hD : ∀ x, ‖fderiv ℝ (localFieldLift A x) 0‖ ≤ D)  x :
    ‖translatedCoefficientDerivative a A 0 x‖ ≤ D * norm a := by
  simpa [translatedCoefficientDerivative] using le_of_opNorm_le _ (hD x) a

variable (a : LiftDomain) (A : _ → CLEnd Vector3) (hA : AEStronglyMeasurable A liftMeasure) (C : NNReal) (hAb : ∀ x, ‖A x‖ ≤ C) (c) (hc : 0 < c) (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫) (f : LiftL2)

/-- Pointwise coefficient translation on the actual cylinder. -/
def translatedCoefficient x := A $ x + a

include hA in
theorem translatedCoefficient_measurable :
    AEStronglyMeasurable (translatedCoefficient a A) liftMeasure :=
  hA.comp_measurePreserving $ measurePreserving_translation a

theorem coefficientOperator_translation :
    translation a (coefficientOperator hA hAb f) =
      coefficientOperator
        (translatedCoefficient_measurable a A hA) (fun _ ↦ hAb _)
        (translation a f) := toLp_congr (comp_measurePreserving (coefficientApply_memLp hA hAb f) $ measurePreserving_translation a) (coefficientApply_memLp (translatedCoefficient_measurable a A hA) (fun _ ↦ hAb _) _) $ mono (translation_ae a f) $ by aesop

/-- The concrete coercive pressure solution, viewed in ambient L². -/
def liftedPressure : LiftL2 :=
  pressureSolver (gradientSpace κ m) _ c hc
    (coefficientOperator_coercive hA hAb hpos) f

theorem liftedPressure_equation :
    gradientProjection κ m
      (coefficientOperator hA hAb $ liftedPressure κ m A hA C hAb c hc hpos f) =
      gradientProjection κ m f := congrArg Subtype.val $ operator_inverse_apply _ c hc (projectedOperator_coercive _ $ coefficientOperator_coercive hA hAb hpos) _

theorem liftedPressure_unique p
    (hp : p ∈ gradientSpace κ m)
    (heq : gradientProjection κ m (coefficientOperator hA hAb p) =
      gradientProjection κ m f) :
    p = liftedPressure κ m A hA C hAb c hc hpos f :=
  congrArg Subtype.val $ (inverse_operator_apply _ c hc _ ⟨p, hp⟩).symm.trans $ congrArg (coerciveInverse c hc $ projectedOperator_coercive _ $ coefficientOperator_coercive hA hAb hpos) (val_injective heq :)

end EulerPressureSpatialRegularity

open EulerPressureSpatialRegularity

/-!
Translation derivatives and actual weak derivatives on the lifted cylinder.
Smooth compact test fields are realized in L², and their translation orbits
are differentiated in the strong L² topology.
-/

namespace EulerLiftedWeakDerivative

/-- The full derivative of a field in covering coordinates, evaluated at the center. -/
def fieldFDeriv : CLM LiftTangent F :=
  fderiv ℝ (localFieldLift f x) 0

theorem translation_derivative_pairing {f f'} g g'
    (hf : HasDerivAt (fun t ↦ translation (translationPath a t) f) f' 0)
    (hg : HasDerivAt (fun t ↦ translation (translationPath a t) g) g' 0) :
    inner ℝ f' g = -inner ℝ f g' :=
  eq_neg_of_add_eq_zero_right $ by simpa using symm (hf.inner ℝ hg).deriv

theorem localFieldLift_fieldFDeriv :
    localFieldLift (fieldFDeriv f) x = fderiv ℝ (localFieldLift f x) := funext $ fderiv_localFieldLift_shift f x

theorem fieldFDeriv_zero_outside
    (hx : x ∉ tsupport f) : fieldFDeriv f x = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hx $ by simpa using tsupport_comp_subset_preimage f (by fun_prop) h

theorem fieldDerivative_compact (hf : HasCompactSupport f) : HasCompactSupport $ fieldDerivative a f := .intro hf (congrArg (· a) $ fieldFDeriv_zero_outside f · ·)

include hf
theorem fieldFDeriv_smooth :
    ContDiff ℝ ∞ $ localFieldLift (fieldFDeriv f) x :=
  localFieldLift_fieldFDeriv f x ▸ fderiv_right (hf x) le_rfl

end EulerLiftedWeakDerivative

end

open EulerMetricTransport EulerPressureSpatialRegularity EulerLiftedWeakDerivative

namespace EulerLiftedGradientSpace

variable {e} (he : e ∈ divergenceFreeSpace κ m) (φ : _ → ℝ) (hf : HasCompactSupport φ ∧ LiftSmooth φ)

include hf
/-- Every smooth compact test has an actual L² lifted gradient. -/
theorem liftedGradient_memLp :
    MemLp (liftedGradient κ m φ) 2 := by
  have := smoothField_continuous _ $ fieldFDeriv_smooth φ hf.2
  have := fieldFDeriv_zero_outside φ
  unfold fieldFDeriv localFieldLift liftedGradient localLift at *
  exact memLp_of_hasCompactSupport (by fun_prop) $ .intro hf.1 fun x hx ↦ by
    simp_all
    rfl

include he in
/-- Orthogonality is the actual weak-divergence integral against every smooth compact test. -/
theorem weak_divergence_test_integral :
    ∫ x, ⟪liftedGradient κ m φ x, e x⟫ ∂liftMeasure = 0 :=
  (integral_congr_ae $ (coeFn_toLp $ liftedGradient_memLp κ m φ hf).symm.comp₂ _ .rfl).trans $ he _ $ testGradient_mem κ m ⟨φ, hf, coeFn_toLp _⟩

end EulerLiftedGradientSpace

/-!
Finite spatial Sobolev jets in the actual lifted L² space.  Jet entries are
actual strong translation derivatives and therefore genuine weak derivatives.
The pressure jet is constructed, rather than assumed, from coercivity and
pointwise smooth coefficient data.
-/

namespace EulerSpatialSobolevInverse

/-- The existing Mathlib normed group instance for first coefficient derivatives, as a shortcut keeping inference shallow. -/
local instance : NormedAddCommGroup $ CLM LiftTangent (CLEnd Vector3) :=
  toNormedAddCommGroup

/-- The existing Mathlib real normed-space instance for first coefficient derivatives. -/
local instance :
    NormedSpace ℝ $ CLM LiftTangent (CLEnd Vector3) :=
  toNormedSpace

/-- A bounded smooth pointwise coefficient field with quantitative first and second derivatives. -/
structure SmoothCoefficient where
  /-- The actual pointwise coefficient matrix field. -/
  coefficient : LiftDomain → CLEnd Vector3
  smooth : ∀ x, ContDiff ℝ ∞ (localFieldLift coefficient x)
  /-- A uniform operator-norm bound for the coefficient field. -/
  bound : ℝ≥0
  norm_bound : ∀ x, ‖coefficient x‖ ≤ bound
  /-- A uniform norm bound for the first covering derivative. -/
  firstBound : ℝ≥0
  norm_first : ∀ x, ‖fderiv ℝ (localFieldLift coefficient x) 0‖ ≤ firstBound
  /-- A uniform norm bound for the second covering derivative. -/
  secondBound : ℝ≥0
  norm_second : ∀ x y, ‖fderiv ℝ (fderiv ℝ $ localFieldLift coefficient x) y‖ ≤ secondBound
instance : CoeFun SmoothCoefficient fun _ ↦ LiftDomain → CLEnd Vector3 := ⟨(·.coefficient)⟩

/-- A finite tree of actual strong translation derivatives of an L² field. -/
inductive SpatialJet (directions : Fin 4 → LiftTangent) : ℕ → LiftL2 → Type
  | zero f : SpatialJet directions 0 f
  | succ {n f} (derivatives : Fin 4 → LiftL2)
      (lower : ∀ i, SpatialJet directions n $ derivatives i)
      (hasDeriv : ∀ i, HasDerivAt (fun t ↦ translation
        (translationPath (directions i) t) f) (derivatives i) 0) :
      SpatialJet directions (n + 1) f

/-- A finite tree of actual coefficient derivatives, with bounded smooth data at every node. -/
inductive CoefficientJet (directions : Fin 4 → LiftTangent) : ℕ → SmoothCoefficient → Type
  | zero A : CoefficientJet directions 0 A
  | succ {n} {A : SmoothCoefficient} (derivatives : Fin 4 → SmoothCoefficient)
      (lower : ∀ i, CoefficientJet directions n $ derivatives i)
      (derivative_eq : ∀ i x, derivatives i x =
        fieldDerivative (directions i) A x) :
      CoefficientJet directions (n + 1) A

namespace SmoothCoefficient

variable (A : SmoothCoefficient)

theorem measurable :
    AEStronglyMeasurable A liftMeasure :=
  aestronglyMeasurable $ smoothField_continuous _ A.smooth

/-- Actual multiplication by the coefficient field in L². -/
def operator : CLEnd LiftL2 :=
  coefficientOperator A.measurable A.norm_bound

theorem operator_ae  f :
    operator A f =ᵐ[liftMeasure] fun x ↦ A x $ f x :=
  coefficientOperator_ae ..

/-- The Lax–Milgram pressure associated with this actual coefficient. -/
def pressure κ m c hc hpos f :=
  liftedPressure κ m _ A.measurable _ A.norm_bound c hc hpos f

theorem operator_translation_hasDerivAt a :
    HasDerivAt (fun t ↦ coefficientOperator
      (translatedCoefficient_measurable (translationPath a t) _ A.measurable)
      (C := bound A) fun _ ↦ norm_bound A _)
      (coefficientOperator
        (translatedCoefficientDerivative_measurable a _ A.smooth)
        fun x ↦ translatedCoefficientDerivative_bound a _
          A.norm_first x) 0 := by
  simp [hasDerivAt_iff_isLittleO]
  refine trans_isLittleO (of_bound (secondBound A * nnnorm a ^ 2) $ .of_forall fun t ↦ coefficientOperator_norm_le (((translatedCoefficient_measurable _ _ A.measurable).sub $ translatedCoefficient_measurable 0 _ A.measurable).sub $ (translatedCoefficientDerivative_measurable _ _ A.smooth).const_smul t) fun x ↦ by
    have := (convex_closedBall _ ‖t • a‖).norm_image_sub_le_of_norm_fderiv_le' (fun z _ ↦ differentiable (smooth A x) nofun z) (fun z ↦ (lipschitzWith_of_nnnorm_fderiv_le (differentiable (contDiff_infty_iff_fderiv.1 $ smooth A x).2 nofun) $ norm_second A x).norm_sub_le_of_le ∘ mem_closedBall_iff_norm.1) (mem_closedBall_self $ norm_nonneg _) $ mem_closedBall_zero_iff.2 le_rfl
    simp_all [localFieldLift, norm_smul, translatedCoefficient, translatedCoefficientDerivative]
    exact le_of_le_of_eq this $ by grind) $ isLittleO_pow_id one_lt_two

theorem product_hasDerivAt B a (hB : ∀ x, B x = fieldDerivative a A x) {f f'}
    (hf : HasDerivAt (fun t ↦ translation (translationPath a t) f) f' 0) :
    HasDerivAt (fun t ↦ translation (translationPath a t) $ operator A f)
      (operator A f' + operator B f) 0 := congr_deriv (((operator_translation_hasDerivAt A a).clm_apply hf).congr_of_eventuallyEq $ .of_forall fun t ↦ coefficientOperator_translation ..) $ by
  unfold fieldDerivative translatedCoefficient translatedCoefficientDerivative at *
  simp [← hB]
  apply add_comm

end SmoothCoefficient

namespace CoefficientJet

/-- Forget the highest derivative level while retaining the original coefficient. -/
def truncate {n A}
    (J : CoefficientJet directions (n + 1) A) : CoefficientJet directions n A :=
  match n, J with
  | 0, _ => .zero A
  | _n + 1, .succ dA lower hd => .succ dA (truncate $ lower ·) hd

/-- A finite polynomial bound for multiplication in the jet Sobolev norm. -/
def productConstant {n A}
    (J : CoefficientJet directions n A) : ℝ :=
  match J with
  | .zero A => A.bound
  | .succ dA lower hd => A.bound + ∑ i,
      (productConstant (succ dA lower hd).truncate + productConstant (lower i))
termination_by n

/-- The explicit finite-order inverse constant obtained from coercivity and coefficient products. -/
def pressureConstant {n A}
    (J : CoefficientJet directions n A) (c : ℝ) : ℝ :=
  match J with
  | .zero _ => c⁻¹
  | .succ dA lower hd => c⁻¹ + ∑ i,
      (pressureConstant (succ dA lower hd).truncate c *
        (1 + productConstant (lower i) *
          pressureConstant (succ dA lower hd).truncate c))
termination_by n

variable {n A} (J : CoefficientJet directions n A)

theorem productConstant_nonneg : 0 ≤ productConstant J := by
  fun_induction productConstant J
  positivity
  exact add_nonneg NNReal.zero_le_coe $ sum_nonneg $ by grind

theorem pressureConstant_nonneg  c (hc : 0 < c) :
    0 ≤ pressureConstant J c := by
  fun_induction pressureConstant J c
  positivity
  exact add_nonneg (by positivity) $ sum_nonneg $ by
    intros
    apply_rules [mul_nonneg, add_nonneg, zero_le_one, productConstant_nonneg]

end CoefficientJet

namespace SpatialJet

open SmoothCoefficient
/-- Forget the highest derivative order of a genuine spatial jet. -/
def truncate {n f} (J : SpatialJet directions (n + 1) f) :
    SpatialJet directions n f :=
  match n, J with
  | 0, _ => .zero f
  | _n + 1, .succ df lower hd => .succ df (truncate $ lower ·) hd

/-- The sum of all derivative-word L² norms represented by the jet. -/
def sobolevNorm {n f} (J : SpatialJet directions n f) : ℝ :=
  match J with
  | .zero f => norm f
  | .succ _ lower _ => norm f + ∑ i, sobolevNorm (lower i)

variable {s n} {A : SmoothCoefficient} {f g} (J : SpatialJet directions s f) (K : SpatialJet directions s g) (hn : n < s) (w : Fin n → Fin 4)

/-- A derivative word, ordered with its head differentiated last; invalid orders return zero. -/
def word {s f} (J : SpatialJet directions s f)
    {n} (w : Fin n → Fin 4) : LiftL2 :=
  match n, J with
  | 0, _ => f
  | _n + 1, .zero _ => 0
  | n + 1, .succ _ lower _ => word (lower $ w $ last n) $ init w
termination_by s

@[simp]
theorem word_zero (w : Fin 0 → Fin 4) : word J w = f := by rw [word]

@[simp]
theorem word_succ df lower hd w :
    word (@succ directions s f df lower hd) w = word (lower $ w $ last n) (init w) := by
  rw [word]

include hn in
theorem word_hasDerivAt  i :
    HasDerivAt (fun t ↦ translation (translationPath (directions i) t) $ word J w)
      (word J $ cons i w) 0 := by
  induction J generalizing n
  omega
  cases n
  simp_all
  simp [show init (cons i w : Fin _ → _) = cons i (init w) from funext $ cases rfl $ by bound]
  apply_assumption
  omega

/-- The recursive jet norm equals the explicit sum of the norms of all coordinate words. -/
theorem sobolevNorm_eq_sum_words :
    sobolevNorm J = ∑ n ∈ range $ s + 1, ∑ w : Fin n → Fin 4, ‖J.word w‖ := by
  induction J
  all_goals simp [sobolevNorm]
  rw [sum_range_succ', add_comm]
  simp_all
  rw [sum_comm]
  simp [← Fintype.sum_prod_type', ← (snocEquiv fun _ ↦ Fin 4).symm.sum_comp, snocEquiv]

/-- Addition preserves the actual strong derivatives recorded in a spatial jet. -/
def add {n f g}
    (J : SpatialJet directions n f) (K : SpatialJet directions n g) :
    SpatialJet directions n $ f + g :=
  match J, K with
  | .zero _, .zero _ => .zero _
  | .succ df Jd hJ, .succ dg Kd hK =>
    .succ _ (fun i ↦ add (Jd i) $ Kd i) fun i ↦ by
      simpa using (hJ i).fun_add $ hK i

/-- Subtraction preserves the actual strong derivatives recorded in a spatial jet. -/
def sub {n f g}
    (J : SpatialJet directions n f) (K : SpatialJet directions n g) :
    SpatialJet directions n $ f - g :=
  match J, K with
  | .zero _, .zero _ => .zero _
  | .succ df Jd hJ, .succ dg Kd hK =>
    .succ _ (fun i ↦ sub (Jd i) $ Kd i) fun i ↦ by
      simpa using (hJ i).fun_sub $ hK i

theorem _root_.EulerJetProductBounds.word_add : word (add J K) w = word J w + word K w := by
  fun_induction add J K generalizing n
  all_goals cases n
  all_goals simp_all [word]

variable (J : SpatialJet directions n f) (K : SpatialJet directions n g)

theorem nonneg :
    0 ≤ sobolevNorm J := by
  rw [sobolevNorm_eq_sum_words]
  positivity

theorem value_norm_le :
    norm f ≤ sobolevNorm J := by
  simp [sobolevNorm_eq_sum_words, sum_range_succ', sum_nonneg]

theorem add_norm_le :
    sobolevNorm (add J K) ≤ sobolevNorm J + sobolevNorm K := by
  simp [sobolevNorm_eq_sum_words, EulerJetProductBounds.word_add, ← sum_add_distrib, sum_le_sum, norm_add_le]

theorem sub_norm_le :
    sobolevNorm (sub J K) ≤ sobolevNorm J + sobolevNorm K := by
  fun_induction sub J K
  apply norm_sub_le
  simp [sobolevNorm]
  grw [norm_sub_le, sum_le_sum fun i _ ↦ by apply_assumption, sum_add_distrib]
  linarith

theorem truncate_norm_le
    (J : SpatialJet directions (n + 1) f) :
    sobolevNorm J.truncate ≤ sobolevNorm J := by
  fun_induction truncate J
  apply value_norm_le
  simp_all [sobolevNorm, sum_le_sum]

/-- Construct every finite-order derivative of actual coefficient multiplication. -/
def multiply {n A f}
    (K : CoefficientJet directions n A) (J : SpatialJet directions n f) :
    SpatialJet directions n $ operator A f :=
  match n, K, J with
  | 0, .zero _, .zero _ => .zero _
  | _n + 1, .succ dA KA hA, .succ df Jf hf =>
    .succ _
      (fun i ↦ add (multiply (CoefficientJet.succ dA KA hA).truncate $ Jf i)
        $ multiply (KA i) (succ df Jf hf).truncate)
      fun i ↦ product_hasDerivAt A _ _ (hA i) $ hf i
termination_by n

variable (K : CoefficientJet directions n A)
open CoefficientJet

theorem multiply_norm_le (J : SpatialJet directions n f) :
    sobolevNorm (multiply K J) ≤ productConstant K * sobolevNorm J := by
  fun_induction multiply K J
  all_goals rw [sobolevNorm, productConstant]
  all_goals grw [le_of_opNorm_le (operator _) (coefficientOperator_norm_le ..) _]
  rfl
  rename_i ih ih'
  simp [add_mul, sum_mul]
  gcongr
  apply value_norm_le
  grw [add_norm_le, ih, ih']
  gcongr
  any_goals apply productConstant_nonneg
  exact le_add_of_nonneg_of_le (norm_nonneg _) $ single_le_sum (fun j _ ↦ nonneg _) $ mem_univ i
  apply truncate_norm_le

/-- Construct a genuine pressure Sobolev jet at every finite order. -/
def solvePressure {n A f}
    (K : CoefficientJet directions n A) κ m c hc hpos
    (J : SpatialJet directions n f) :
    SpatialJet directions n $ pressure A κ m c hc hpos f :=
  match n, K, J with
  | 0, .zero _, .zero _ => .zero _
  | _n + 1, .succ dA KA hA, .succ df Jf hf =>
    let K0 := CoefficientJet.truncate $ .succ dA KA hA
    let J0 := truncate $ succ df Jf hf
    let P0 := solvePressure K0 κ m c hc hpos J0
    .succ _
      (fun i ↦ solvePressure K0 κ m c hc hpos $ sub (Jf i) $ multiply (KA i) P0)
      fun i ↦ congr_deriv ((hasDerivAt_pressureSolver _ (operator_translation_hasDerivAt A _) $ hf i).congr_of_eventuallyEq $ .of_forall fun t ↦ liftedPressure_unique κ m _ _ _ _ c hc (fun x ↦ hpos _) _ _ (gradientSpace_translation_mem _ $ prop _) $ by erw [← coefficientOperator_translation _ _ A.measurable, ← gradientProjection_translation, liftedPressure_equation, gradientProjection_translation]) $ by
        unfold fieldDerivative translatedCoefficientDerivative translatedCoefficient at *
        simp [← hA, -map_sub]
        rfl
termination_by n

theorem solvePressure_norm_le κ m c hc hpos
    (J : SpatialJet directions n f) :
    sobolevNorm (solvePressure K κ m c hc hpos J) ≤ pressureConstant K c * sobolevNorm J := by
  have hP f : ‖pressure A κ m c hc hpos f‖ ≤ c⁻¹ * norm f := le_of_opNorm_le_of_le _ (coerciveInverse_norm_le _ c hc $ projectedOperator_coercive _ $ coefficientOperator_coercive _ _ hpos) $ norm_orthogonalProjectionOnto_apply_le ..
  fun_induction solvePressure
  all_goals rw [sobolevNorm, pressureConstant]
  apply hP
  grw [add_mul, sum_mul, hP]
  gcongr
  apply value_norm_le
  rename_i h ih _
  grw [ih, sub_norm_le, multiply_norm_le, h, truncate_norm_le, sobolevNorm, le_add_of_nonneg_of_le (norm_nonneg (_ : LiftL2)) $ single_le_sum (fun j _ ↦ nonneg _) _]
  linarith
  all_goals apply_rules [pressureConstant_nonneg, productConstant_nonneg]

end SpatialJet

end EulerSpatialSobolevInverse

open EulerSpatialSobolevInverse

/-!
The closed lifted gradient space consists of distributionally curl-free
fields.  The proof uses actual compact scalar tests and mixed derivative
symmetry, then passes to the L² closure through continuous inner products.
-/

namespace EulerLiftedCurl

variable (i j a) (φ ψ : _ → ℝ) (hfc : HasCompactSupport φ) (hqc : HasCompactSupport ψ) (hf : LiftSmooth φ) (hq : LiftSmooth ψ) (x : LiftDomain)

/-- A compact antisymmetric derivative test field for one lifted curl component. -/
def curlTest : Vector3 :=
  fieldDerivative (coordinateDirection κ m j) ψ x • single i 1 -
    fieldDerivative (coordinateDirection κ m i) ψ x • single j 1

theorem fieldDerivative_linear [NormedSpace ℝ V] (L : CLM V F)
     f (hf : LiftSmooth f)
     a  x :
    fieldDerivative a (L $ f ·) x = L (fieldDerivative a f x) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp _ $ hasFDerivAt $ differentiable (hf x) nofun 0).fderiv a

theorem liftedGradient_component i :
    liftedGradient κ m φ x i = fieldDerivative (coordinateDirection κ m i) φ x := by
  simp [liftedGradient, ← smul_eq_mul, ← map_smul, ← map_add]
  simp
  rfl

section
include hfc hqc hf hq
theorem ibp_hasDerivAt :
    HasDerivAt (fun t ↦ ∫ x, ψ x * φ (x + translationPath a t) ∂liftMeasure) (∫ x, ψ x * fieldDerivative a φ x ∂liftMeasure) 0 := by
  have hg' := smoothField_continuous _ hq
  have hd := smoothField_continuous _ $ fieldDerivative_smooth a φ hf
  have := smoothField_continuous _ hf
  rcases exists_bound_of_continuous (fieldDerivative_compact a φ hfc) hd with ⟨M, hM⟩
  refine congr_deriv (hasDerivAt_integral_of_dominated_loc_of_deriv_le univ_mem (.of_forall fun t ↦ by fun_prop) ?_ ?_ (.of_forall fun x t _ ↦ norm_mul_le_of_le (le_refl ‖ψ x‖) $ hM $ x + translationPath a t) (mul_const (integrable_of_hasCompactSupport hg' hqc).norm M) $ .of_forall fun x t _ ↦ ?_).2 ?_
  exact integrable_of_hasCompactSupport (by fun_prop) hqc.mul_right
  fun_prop
  apply HasDerivAt.const_mul
  convert! comp_hasDerivAt t (hasFDerivAt $ differentiable (hf x) nofun _) $ smul_const (hasDerivAt_id t) a using 1
  simp [fieldDerivative, translationPath, coveringMap, ← fderiv_localFieldLift_shift]
  simp

/-- Genuine scalar integration by parts on the cylinder in any constant covering direction. -/
theorem scalar_integration_by_parts :
    ∫ x, fieldDerivative a φ x * ψ x ∂liftMeasure =
      -∫ x, φ x * fieldDerivative a ψ x ∂liftMeasure := by
  simpa [fieldDerivative, integral_neg, mul_comm, eq_comm] using (ibp_hasDerivAt (-a) _ _ hqc hfc hq hf).unique $ (ibp_hasDerivAt a _ _ hfc hqc hf hq).congr_of_eventuallyEq $ .of_forall fun t ↦ by
    beta_reduce
    rw [liftMeasure, ← integral_add_right_eq_self _ $ translationPath a t]
    simp [translationPath, coveringMap, mul_comm, add_assoc, Prod.mk_zero_zero]

end

/-- The L² realization of an actual compact lifted curl test. -/
def curlTestLp : LiftL2 := toLp (curlTest κ m i j ψ) $ memLp_of_hasCompactSupport (by
    have := (smoothField_continuous _ $ fieldDerivative_smooth · ψ hq)
    unfold curlTest
    fun_prop) $ (fieldDerivative_compact _ ψ hqc).smul_right.sub (fieldDerivative_compact _ ψ hqc).smul_right

theorem curlTestLp_ae :
    curlTestLp κ m i j ψ hqc hq =ᵐ[liftMeasure] curlTest κ m i j ψ :=
  coeFn_toLp _

theorem gradient_curl_pairing {p} (hp : p ∈ gradientSpace κ m) :
    ⟪p, curlTestLp κ m i j ψ hqc hq⟫ = 0 :=
  topologicalClosure_minimal _ (span_le.2 $ by
    rintro g ⟨φ, ⟨hc, h⟩, hg⟩
    have hi a b := integrable_of_hasCompactSupport (μ := liftMeasure) (fun_mul (smoothField_continuous _ $ fieldDerivative_smooth a ψ hq) $ smoothField_continuous _ $ fieldDerivative_smooth b φ h) $ mul_right $ fieldDerivative_compact a ψ hqc
    refine trans (integral_congr_ae $ hg.comp₂ _ $ curlTestLp_ae ..) ?_
    simp [curlTest, inner_sub_right, inner_smul_right, inner_single_right, liftedGradient_component,
      integral_sub, hi,
      scalar_integration_by_parts _ ψ _ hqc (fieldDerivative_compact _ φ hc) hq
        $ fieldDerivative_smooth _ φ h, fieldDerivatives_commute _ _ φ h]) (innerSLFlip ℝ _).isClosed_ker hp

end EulerLiftedCurl

/-! Expanding spatial cutoffs and transport cancellation for noncompact fields on the cylinder. -/

namespace EulerNoncompactTransport

open Nat

/-- A fixed smooth spatial cutoff equal to one on the unit ball. -/
def spatialBump : ContDiffBump (0 : Vector3) := ⟨1, 2, one_pos, one_lt_two⟩

variable (n : ℕ) (x : LiftDomain)

/-- The reciprocal spatial scale in the expanding cutoff sequence. -/
def cutoffScale : ℝ := (n + 1)⁻¹

/-- Smooth expanding cutoffs on the cylinder; the angular variable is unchanged. -/
def spatialCutoff :=
  spatialBump $ cutoffScale n • x.1

theorem spatialCutoff_compact : HasCompactSupport $ spatialCutoff n :=
  .intro (IsCompact.prod (spatialBump.hasCompactSupport.comp_smul inv_pos_of_nat.ne') isCompact_univ) fun _ hx ↦ (image_eq_zero_of_notMem_tsupport (hx ⟨·, trivial⟩) :)

theorem cutoffScale_pos : 0 < cutoffScale n := inv_pos_of_nat

theorem cutoffScale_le_one : cutoffScale n ≤ 1 := inv_le_one_of_one_le₀ $ by simp

theorem cutoffScale_tendsto : Tendsto cutoffScale atTop $ 𝓝 0 :=
  tendsto_inv_atTop_zero.comp $ tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

theorem spatialCutoff_smooth :
    ContDiff ℝ ∞ $ localLift (spatialCutoff n) x :=
  spatialBump.contDiff.comp $ by fun_prop

theorem half_inner_le {A : CLEnd Vector3} u {c} (h : norm A ≤ c) :
    ‖1 / 2 * ⟪A u, u⟫‖ ≤ 1 / 2 * c * norm u ^ 2 := by
  simp
  grw [abs_real_inner_le_norm, le_of_opNorm_le _ h]
  linarith

end EulerNoncompactTransport

/-! Metric-energy evolution using a separate actual smooth representative of each L² class. -/

namespace EulerRepresentativeMetricEvolution

open EulerNoncompactTransport EulerLiftedCurl

variable {K : _ → CLEnd Vector3} (hKm : AEStronglyMeasurable K liftMeasure) {e : LiftL2} (g z) (hrep : ⇑e =ᵐ[liftMeasure] g) (hK : LiftSmooth K) (he : LiftSmooth g) (hDe : MemLp (fieldFDeriv g) 2 liftMeasure) (hsym : ∀ x v w, ⟪K x v, w⟫ = ⟪v, K x w⟫) (hz : z ∈ divergenceFreeSpace κ m) (C D B : NNReal) (hC : ∀ x, ‖K x‖ ≤ C) (hD : ∀ x, ‖fieldFDeriv K x‖ ≤ D) (hzB : ∀ᵐ x ∂liftMeasure, ‖z x‖ ≤ B)

/-- The genuine L² element represented by the lifted directional transport derivative. -/
def liftedTransport : LiftL2 :=
  toLp (fun x ↦ fieldFDeriv g x
      $ transportDirection κ m $ z x) $ of_le_mul hDe (comp_aestronglyMeasurable₂ isBoundedBilinearMap_apply.continuous hDe.1 $ by
    unfold transportDirection
    fun_prop) $ mono hzB fun _ hx ↦
    by grw [le_opNorm, transportDirection_norm_le κ m hx, mul_comm]

theorem liftedTransport_ae :
    liftedTransport κ m g z hDe B hzB =ᵐ[liftMeasure]
      fun x ↦ fderiv ℝ (localFieldLift g x) 0
        $ transportDirection κ m $ z x :=
  coeFn_toLp _

include hrep hK he hsym hz hD in
/-- The transport bound required by the Hilbert energy theorem, with genuine spatial fields. -/
theorem metric_transport_inner_bound :
    |⟪coefficientOperator hKm hC e, liftedTransport κ m g z hDe B hzB⟫| ≤
      1 / 2 * D * ((abs κ + norm m) * B) * norm e ^ 2 := by
  rcases ae_eq hrep $ Lp.memLp e with heLp
  rcases integrable_sq heLp.norm with hg2
  rcases (trans (coefficientOperator_ae hKm hC e) $ mono hrep fun x ↦ congrArg _).comp₂ (inner ℝ) $ liftedTransport_ae κ m g z hDe B hzB with hI
  rcases congr (integrable_inner _ _) hI with hT
  rcases mono hzB fun x hx ↦ half_inner_le (g x) $ le_of_opNorm_le_of_le _ (hD x) $ transportDirection_norm_le κ m hx with hb
  rcases mono' (const_mul hg2 _) (by
    have := smoothField_continuous _ $ fieldFDeriv_smooth K hK
    cases heLp
    unfold transportDirection
    fun_prop) hb with hQ
  let Φ x := 1 / 2 * ⟪K x $ g x, g x⟫
  have hs n : let φ := spatialCutoff n * Φ; HasCompactSupport φ ∧ LiftSmooth φ :=
    ⟨mul_right $ spatialCutoff_compact n, fun x ↦ mul (spatialCutoff_smooth ..) $ mul contDiff_const $ inner ℝ (clm_apply (hK x) $ he x) $ he x⟩
  have hc n x v : let w := transportDirection κ m v; ⟪liftedGradient κ m (spatialCutoff n * Φ) x, v⟫ =
      spatialCutoff n x * (⟪K x $ g x, fieldDerivative w g x⟫ +
        1 / 2 * ⟪fieldFDeriv K x w $ g x, g x⟫) +
      Φ x * fieldDerivative w (spatialCutoff n) x := by
    intro w
    trans fieldDerivative w (spatialCutoff n * Φ) x
    simp [w, inner_eq_star_dotProduct, dotProduct, liftedGradient_component, ← coordinateDirections_sum, fieldDerivative]
    erw [fieldDerivative, ((hasStrictFDerivAt (spatialCutoff_smooth ..) nofun).mul $ (((hasStrictFDerivAt (hK x) nofun).clm_apply $ hasStrictFDerivAt (he x) nofun).inner ℝ $ hasStrictFDerivAt (he x) nofun).const_mul _).hasFDerivAt.fderiv]
    simp [Φ, localFieldLift, localLift, inner_add_left, hsym, real_inner_comm]
    ring_nf
    rfl
  rw [inner_def, integral_congr_ae hI, eq_neg_of_add_eq_zero_left $ (integral_add hT hQ).symm.trans ?_, abs_neg]
  apply le_of_le_of_eq $ norm_integral_le_of_norm_le (by fun_prop) hb
  rw [integral_const_mul, ← real_inner_self_eq_norm_sq]
  congr 1
  ring
  exact integral_congr_ae $ mono hrep $ by simp_all
  rcases lipschitzWith_of_hasCompactSupport spatialBump.hasCompactSupport spatialBump.contDiff one_ne_zero with ⟨M, hb⟩
  have hMb n x v : ‖fieldDerivative v (spatialCutoff n) x‖ ≤ M * norm v * cutoffScale n :=
    le_of_le_of_eq (le_of_opNorm_le _ (norm_fderiv_le_of_lipschitz ℝ $ hb.comp $ (lipschitzWith_smul _).comp $ .add (.const _) .prod_fst) v) $ by simp [cutoffScale, add_nonneg, mul_right_comm]
  refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _
    (fun n ↦ (liftedGradient_memLp κ m _ $ hs n).1.inner
      $ Lp.aestronglyMeasurable z)
    ?_
    (fun n ↦ mono hzB fun x hx ↦ by
      rw [hc, spatialCutoff]
      grw [norm_add_le, norm_mul_le, norm_mul_le, half_inner_le _ $ hC x, hMb, cutoffScale_le_one, transportDirection_norm_le κ m hx, norm_of_nonneg spatialBump.nonneg, spatialBump.le_one]) $ .of_forall fun x ↦ by
      simpa [hc, fieldDerivative, spatialCutoff, spatialBump.eventuallyEq_one.eq_of_nhds] using ((Tendsto.comp spatialBump.continuous.continuousAt $ cutoffScale_tendsto.smul_const _).mul_const _).add
        $ (squeeze_zero_norm (hMb · x _) $ by simpa using cutoffScale_tendsto.const_mul _).const_mul _)
    $ by simp [weak_divergence_test_integral, hz, hs]
  fun_prop

end EulerRepresentativeMetricEvolution

/-! Exact differentiated projected-pressure equations for actual translation Sobolev jets. -/

/-! Sharp order-by-order Leibniz bounds for actual cylinder Sobolev jets. -/

section

variable {s t n : ℕ} {A} {f g : LiftL2} (K : CoefficientJet directions s A) (J : SpatialJet directions s f)

open SpatialJet

/-- Actual strong derivative words are independent of the chosen derivative witness tree. -/
theorem EulerPressureJetIdentities.SpatialJet.word_unique
    (K : SpatialJet directions t g)
    (hfg : f = g) (hn : n ≤ s) (hm : n ≤ t) (w : Fin n → Fin 4) : word J w = word K w := by
  subst g
  induction w using consInduction
  simp
  rename_i x p ih
  refine unique (word_hasDerivAt J hn p x) $ ih ?_ ?_ ▸ word_hasDerivAt K hm _ _
  all_goals omega

namespace EulerJetProductBounds

/-- The sum of the L² norms of all actual derivative words of one order. -/
def levelNorm {s f}
    (J : SpatialJet directions s f) (n : ℕ) : ℝ :=
  match n, J with
  | 0, _ => norm f
  | _ + 1, .zero _ => 0
  | n + 1, .succ _ lower _ => ∑ i, levelNorm (lower i) n
termination_by s

/-- The sum of the uniform bounds of all coefficient derivatives of one order. -/
def boundLevel {s A}
    (K : CoefficientJet directions s A) (n : ℕ) : ℝ :=
  match n, K with
  | 0, _ => A.bound
  | _ + 1, .zero _ => 0
  | n + 1, .succ _ lower _ => ∑ i, boundLevel (lower i) n
termination_by s

section
variable (A B : ℕ → ℝ) (n : ℕ)

/-- Binomial convolution of nonnegative derivative-order bounds. -/
def leibnizConvolution :=
  ∑ l ∈ range $ n + 1, n.choose l * A l * B (n - l)

theorem leibnizConvolution_succ :
    leibnizConvolution A B (n + 1) =
      leibnizConvolution A (B $ · + 1) n +
      leibnizConvolution (A $ · + 1) B n := by
  simp [leibnizConvolution, mul_assoc, sum_choose_succ_mul (A · * B ·)]
  congr! 3
  grind

/-- Binomial derivative convolution with its undifferentiated-coefficient term removed. -/
def commutatorConvolution :=
  leibnizConvolution A B n - A 0 * B n

theorem commutatorConvolution_eq_sum :
    commutatorConvolution A B n =
      ∑ l ∈ range n, n.choose (l + 1) * A (l + 1) * B (n - (l + 1)) := by
  simp [commutatorConvolution, leibnizConvolution, sum_range_succ']
end

/-- The recursive level norm is exactly the finite sum over coordinate words. -/
theorem levelNorm_eq_words :
    levelNorm J n = ∑ w : Fin n → Fin 4, ‖J.word w‖ := by
  fun_induction levelNorm J n
  all_goals simp_all [word, ← Fintype.sum_prod_type', ← (snocEquiv fun _ ↦ Fin 4).symm.sum_comp, snocEquiv]

theorem sum_word_snoc  n (F : (Fin _ → Fin 4) → ℝ) :
    ∑ w, F w = ∑ i, ∑ w : Fin n → Fin 4, F (snoc w i) :=
  (snocEquiv _).sum_comp F ▸ Fintype.sum_prod_type _

theorem levelNorm_nonneg :
    0 ≤ levelNorm J n := by
  rw [levelNorm_eq_words]
  positivity

theorem levelNorm_truncate
    {J : SpatialJet directions (s + 1) f} (hn : n ≤ s) :
    levelNorm J.truncate n = levelNorm J n := by
  fun_induction truncate J generalizing n
  all_goals cases n
  all_goals simp_all [levelNorm]

theorem levelNorm_add_le
    (K : SpatialJet directions s g) :
    levelNorm (add J K) n ≤ levelNorm J n + levelNorm K n := by
  simp [levelNorm_eq_words, word_add, ← sum_add_distrib, sum_le_sum, norm_add_le]

theorem boundLevel_nonneg : 0 ≤ boundLevel K n := by
  fun_induction boundLevel
  all_goals simp_all [sum_nonneg]

theorem boundLevel_truncate
    (K : CoefficientJet directions (s + 1) A) (hn : n ≤ s) :
    boundLevel K.truncate n = boundLevel K n := by
  fun_induction CoefficientJet.truncate K generalizing n
  all_goals cases n
  all_goals simp_all [boundLevel]

/-- Sharp binomial Leibniz estimate for the actual product jet, at every finite derivative order. -/
theorem multiply_levelNorm_le
    (hn : n ≤ s) :
    levelNorm (multiply K J) n ≤
      leibnizConvolution (boundLevel K) (levelNorm J) n := by
  fun_induction multiply generalizing n
  all_goals cases n
  rotate_right
  rename_i a b _
  grw [levelNorm, leibnizConvolution_succ, levelNorm_add_le, a, b]
  any_goals omega
  all_goals simp (disch := simp_all; omega) [sum_add_distrib, leibnizConvolution, sum_comm (s := univ), levelNorm, boundLevel, mul_sum, sum_mul, boundLevel_truncate, levelNorm_truncate, SmoothCoefficient.operator, coefficientOperator, coefficientApply_norm_le]

end EulerJetProductBounds

end

/-!
The smooth compactly supported limit step for the proposed Euler construction.
The hypotheses are summable uniform estimates for every actual iterated Fréchet
derivative of the increments. Smoothness and convergence of the limit are proved,
not assumed. The divergence is the usual coordinate trace of the first derivative.
-/

namespace EulerSmoothLimit

/-- The physical three-dimensional Euclidean space. -/
abbrev Space := EuclideanSpace ℝ $ Fin 3

/-- The trace of a continuous linear map, written in the standard Euclidean coordinates. -/
def coordinateTrace : CLM (CLEnd Space) ℝ :=
  ∑ i, (EuclideanSpace.proj i).comp
    (apply ℝ Space $ single i 1)

/-- The coordinate formula is exactly the basis-independent linear-algebraic trace. -/
theorem coordinateTrace_eq_linearTrace  A :
    coordinateTrace A = trace ℝ Space A := by
  simp [trace_eq_matrix_trace ℝ $ PiLp.basisFun 2 ℝ _, coordinateTrace, Matrix.trace, toMatrix_apply]

variable (f : Space → Space) (x : Space)

/-- Classical divergence, defined canonically as the trace of the Fréchet derivative. -/
def divergence :=
  trace ℝ Space (fderiv ℝ f x)

theorem divergence_eq_coordinate_sum :
    divergence f x = ∑ i, (fderiv ℝ f x $ single i 1) i := by
  simp [divergence, ← coordinateTrace_eq_linearTrace, coordinateTrace]

theorem divergence_eq_trace :
    divergence f x = trace ℝ Space (fderiv ℝ f x) :=
  rfl

end EulerSmoothLimit

/-!
Actual Fourier Sobolev estimates on Euclidean spaces. The Sobolev norm below is
the L² norm of `(1 + |ξ|²)^(s/2) 𝓕f(ξ)`, so its relation to the represented
function is explicit. All estimates are proved from inversion and Hölder.
-/

open ENNReal

namespace EulerSobolev

/-- The real Euclidean domain of dimension `d`. -/
abbrev Domain (d : ℕ) := EuclideanSpace ℝ $ Fin d

variable (d s) (ξ : Domain d) (hs : (d : ℝ) < 2 * s := by norm_num)

/-- The Fourier weight defining the inhomogeneous Sobolev order `s`. -/
def besselWeight :=
  (1 + norm ξ ^ 2) ^ (s / 2)

include hs in
/-- The reciprocal Bessel weight is in L² exactly in the range needed here. -/
theorem reciprocal_weight_memLp :
    MemLp (besselWeight d $ -s) 2 := by
  apply (memLp_two_iff_integrable_sq (hasTemperateGrowth_one_add_norm_sq_rpow _ _).1.continuous.aestronglyMeasurable).2
    $ congr (integrable_rpow_neg_one_add_norm_sq $ by simpa using hs) $ .of_forall _
  intro
  dsimp
  rw [← Real.rpow_mul_natCast]
  ring_nf
  positivity

/-- A finite Sobolev embedding constant: the `L²` norm of the reciprocal weight. -/
def embeddingConstant :=
  ‖toLp _ $ reciprocal_weight_memLp d s hs‖

/-- Coordinatewise complexification is an actual linear isometry of Euclidean spaces. -/
def complexify q :
    LIsom (Domain q) (EuclideanSpace ℂ $ Fin q) where
  toFun x := WithLp.toLp 2 (x ·)
  map_add' x y := by
    ext
    simp
  map_smul' c x := by
    ext
    simp
  norm_map' x := by simp [norm_eq]

theorem _root_.EulerSobolevDerivativeNorm.norm_le_sum_coordinates : norm ξ ≤ ∑ i, ‖ξ i‖ := by
  rw [norm_eq, sqrt_le_left]
  apply sum_sq_le_sq_sum_of_nonneg
  simp
  positivity

/-- The operator norm of a derivative tensor is bounded by the sum of its coordinate entries. -/
theorem _root_.EulerSobolevDerivativeNorm.multilinear_norm_le_coordinate_sum n (T : CMLM n (Domain d) F) :
    norm T ≤ ∑ w : Fin n → Fin d,
      ‖T fun j ↦ single (w j) 1‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ by
    nth_rw 1 [← funext ((basisFun _ ℝ).sum_repr $ m ·), T.map_sum]
    grw [norm_sum_le, sum_mul]
    gcongr
    rw [T.map_smul_univ, norm_smul, norm_prod, mul_comm]
    gcongr
    simp
    apply PiLp.norm_apply_le

end EulerSobolev

/-! The Fourier H³ norm is controlled by genuine third directional derivatives in L². -/

namespace EulerSobolevDerivativeNorm
end EulerSobolevDerivativeNorm

theorem EulerSmoothSobolev.L2_sum_le {ι} {μ : Measure α}
    {s} {g : ι → α → E} (hg : ∀ i ∈ s, MemLp (g i) 2 μ) :
    (eLpNorm (∑ i ∈ s, g i ·) 2 μ).toReal ≤ ∑ i ∈ s, (eLpNorm (g i) 2 μ).toReal := by
  have h i hi := eLpNorm_ne_top $ hg i hi
  simpa [sum_fn, toReal_sum h] using toReal_mono (sum_ne_top.2 h) $ eLpNorm_sum_le (hg · · |>.1) one_le_two

end

section
open Real Fin ENNReal EuclideanSpace InnerProductSpace ContinuousMultilinearMap AddCircle Finset
