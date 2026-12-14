import PDE.Sobolev.Resolvent
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Hilbert Sobolev spaces on ℝ³ × 𝕋 and heat smoothing

The Hilbert space of cylinder fields with square-integrable derivative words, its bounded operators
and derivatives, Gaussian heat smoothing on the cylinder, strong operator derivatives, the cylinder
heat equation, and reflection symmetries.
-/

noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset

open EulerLiftedGradientSpace EulerPressureSpatialRegularity MeasureTheory Set EulerSpatialSobolevInverse Real EulerCylinderMollifier EulerCylinderSobolev Fin ProbabilityTheory EulerCylinderCoordinates EulerJetProductBounds Submodule Subtype Function
open scoped Topology ENNReal NNReal
open Classical (choice)
set_option maxHeartbeats 500000

-- Merged_CylinderSobolevSpace
variable {q : ℕ}
namespace EulerCylinderSobolevSpace
open Nat ClosedSubmodule ContinuousLinearMap Pi SpatialJet

/-! A complete cylinder Sobolev space constructed from closed graphs of actual L² derivatives. -/

theorem translations_commute a b f :
    translation a (translation b f) = translation b (translation a f) := by
  simp [translation_add, add_comm]

/-- A coordinate derivative word of length at most the Sobolev order. -/
abbrev SobolevWord (q : ℕ) := Σ n : Fin $ q + 1, Fin n.val → Fin 4

/-- An edge joining a derivative word to one further coordinate derivative. -/
abbrev SobolevEdge q := Σ n : Fin q, (Fin n → Fin 4) × Fin 4

/-- The empty derivative word. -/
def emptyWord q : SobolevWord q := ⟨⟨0, zero_lt_succ q⟩, elim0⟩

variable (e : SobolevEdge q)

open Metric in
/-- The closed graph of the actual strong translation derivative. -/
def closedDerivativeGraph (a : LiftTangent) : ClosedSubmodule ℝ (LiftL2 × LiftL2) :=
  ⟨⟨⟨⟨{p | HasDerivAt (fun t ↦ translation (translationPath a t) p.1) p.2 0}, fun hp hq ↦ by simpa using hp.fun_add hq⟩, hasDerivAt_const 0 0⟩, fun r _ hp ↦ by simpa [Pi.smul_def] using hp.const_smul r⟩, by
    refine IsSeqClosed.isClosed fun v p hv hvp ↦ ?_
    simpa using hasDerivAt_of_tendstoUniformly (g' := fun t ↦ translation (translationPath a t) p.2)
      (tendstoUniformly_iff.2 fun ε h ↦ (((continuous_snd.tendsto p).comp hvp).eventually $ ball_mem_nhds _ h).mono fun n hn t ↦ by rwa [LinearIsometry.dist_map, dist_comm])
      (.of_forall fun n ↦ translation_hasDerivAt_all $ hv n)
      (fun t ↦ (translation _).continuous.continuousAt.tendsto.comp $ (continuous_fst.tendsto p).comp hvp) 0⟩

/-- Evaluation of the two endpoints of a derivative edge is continuous linear. -/
def edgeEvaluation :
    CLM (SobolevWord q → LiftL2) (LiftL2 × LiftL2) :=
  (proj ⟨⟨e.1, by omega⟩, e.2.1⟩).prod $ proj ⟨⟨e.1 + 1, by omega⟩, cons e.2.2 e.2.1⟩

/-- The closed linear space of finite arrays satisfying every genuine derivative compatibility. -/
def sobolevSubspace q : ClosedSubmodule ℝ $ SobolevWord q → LiftL2 :=
  ⨅ e : SobolevEdge q,
    (closedDerivativeGraph $ standardDirection e.2.2).comap (edgeEvaluation e)

/-- The actual cylinder Sobolev space, with the complete finite-array norm. -/
abbrev SobolevSpace (q : ℕ) := sobolevSubspace q

/-- The Sobolev norm is the norm inherited from the underlying submodule of derivative arrays. -/
instance sobolevNormedAddCommGroup (q : ℕ) : NormedAddCommGroup $ SobolevSpace q :=
  inferInstanceAs $ NormedAddCommGroup (sobolevSubspace q).toSubmodule

/-- Scalar multiplication uses the same inherited norm as the derivative array. -/
instance sobolevNormedSpace (q : ℕ) : NormedSpace ℝ $ SobolevSpace q :=
  inferInstanceAs $ NormedSpace ℝ (sobolevSubspace q).toSubmodule

variable {n : ℕ} (u : SobolevSpace q)
/-- The underlying L² field of a Sobolev derivative array. -/
def value := u.val $ emptyWord q

/-- A valid derivative word in the array. -/
def word (hn : n ≤ q) (w : Fin n → Fin 4) :=
  u.val ⟨⟨n, lt_succ_of_le hn⟩, w⟩

/-- The defining compatibility is a genuine strong derivative of an L² translation orbit. -/
theorem word_hasDerivAt (hn : n < q)
     w  i :
    HasDerivAt (fun t ↦ translation (translationPath (standardDirection i) t)
      $ word u hn.le w) (word u (succ_le_of_lt hn) $ cons i w) 0 :=
  mem_iInf.mp u.property ⟨⟨n, hn⟩, w, i⟩

/-- A derivative coordinate depends only on the underlying field. -/
theorem word_of_value_eq {p} v
    (h : value u = value v) hu (hv : n ≤ p)
    w : word u hu w = word v hv w := by
  induction w using consInduction
  exact h
  rename_i i w ih
  exact (word_hasDerivAt u (by omega) w i).unique $ ih (by omega) (by omega) ▸ word_hasDerivAt v (by omega) w i

/-- A closed Sobolev coordinate agrees with the corresponding classical word. -/
theorem word_ae hn (w : Fin n → Fin 4) f
    (hrep : value u =ᵐ[liftMeasure] f)
    (hf : LiftSmooth f) :
    word u hn w =ᵐ[liftMeasure] iteratedFieldDerivative w f := by
  induction w using consInduction
  exact hrep
  rename_i i w ih
  simpa using EulerStrongSmoothJet.translation_derivative_ae
    _ _ _ (ih $ by omega) (iteratedFieldDerivative_smooth _ _ hf)
    $ word_hasDerivAt u (by omega) w i

variable {f} (J : SpatialJet standardDirection q f)
/-- Every finite strong derivative jet defines an element of the complete Sobolev space. -/
def ofJet :
    SobolevSpace q :=
  ⟨fun w ↦ J.word w.2, mem_iInf.mpr fun e ↦ J.word_hasDerivAt e.1.2 ..⟩

/-- The underlying field of the array constructed from a jet is unchanged. -/
@[simp]
theorem value_ofJet :
    value (ofJet J) = f := word_zero ..

/-- A Sobolev array is uniquely determined by its underlying L² field. -/
theorem value_injective : Injective (value (q := q)) :=
  fun u v huv ↦ Subtype.ext $ funext fun ⟨n, w⟩ ↦
    word_of_value_eq u v huv n.is_le n.is_le w

-- Merged_CylinderSobolevOperators

def arrayOperator q : CLM (SobolevSpace q) (SobolevWord q → LiftL2) :=
  (sobolevSubspace q).toSubmodule.subtypeL

def valueOperator q : CLM (SobolevSpace q) LiftL2 :=
  (proj $ emptyWord q).comp $ arrayOperator q

def wordOperator (w : SobolevWord q) : CLM (SobolevSpace q) LiftL2 :=
  (proj w).comp $ arrayOperator q

theorem word_cast {m} (h : n = m) (hn : n ≤ q) (hm : m ≤ q)
    w : word u hn (w ∘ Fin.cast h) = word u hm w := by
  bound

/-- Extract a derivative with all its remaining coordinates by appending the given word. -/
def wordAtLevel {s : ℕ} (q n) (w : Fin n → Fin 4) (h : n+q ≤ s) :
    SobolevSpace s →L[ℝ] SobolevSpace q :=
  let index (a : SobolevWord q) : SobolevWord s :=
    ⟨⟨a.1.val+n, by omega⟩, append a.2 w⟩
  ((compRightL ℝ _ index).comp $ arrayOperator s).codRestrict
    (sobolevSubspace q).toSubmodule fun u ↦ mem_iInf.mpr fun ⟨m, v, i⟩ ↦ by
      change HasDerivAt _ (word u (by omega) _) 0
      rw [append_cons, word_cast]
      exact word_hasDerivAt u (by omega) (append v w) i

theorem wordAtLevel_word {s} q n w (h : n+q ≤ s)
    u {m} (hm : m ≤ q) v :
    word (wordAtLevel q n w h u) hm v =
      word u (by omega : m+n ≤ s) (append v w) := rfl

@[simp] theorem wordAtLevel_value {s} q n w (h : n+q ≤ s)
    u :
    value (wordAtLevel q n w h u) = word u (by omega) w := by
  change word u (by omega) (append elim0 w) = _
  rw [append_left_nil _ _ rfl, word_cast]

theorem word_norm_le  w : ‖u.val w‖ ≤ norm u :=
  norm_le_pi_norm _ w

def sumNorm := ∑ w : SobolevWord q, ‖u.val w‖

theorem norm_le_sumNorm : norm u ≤ sumNorm u :=
  (pi_norm_le_iff_of_nonempty u.1).2 fun w ↦ single_le_sum (fun _ _ ↦ norm_nonneg _) $ mem_univ w

theorem sumNorm_le_card_norm :
    sumNorm u ≤ (Fintype.card $ SobolevWord q) * norm u :=
  le_of_le_of_eq (sum_norm_apply_le_norm _) $ nsmul_eq_mul ..

def liftOperator q (A : CLEnd LiftL2)
    (hA : ∀ a f, A (translation a f) = translation a (A f)) :
    CLEnd (SobolevSpace q) :=
  ((pi fun w ↦ A.comp $ proj w).comp
    $ arrayOperator q).codRestrict (sobolevSubspace q).toSubmodule fun u ↦ mem_iInf.mpr fun e ↦
      (A.hasFDerivAt.comp_hasDerivAt 0 (word_hasDerivAt u (by omega) e.2.1 e.2.2)).congr_of_eventuallyEq $ .of_forall fun _ ↦ (hA _ _).symm

def sobolevTranslation q a :=
  liftOperator q (translation a).toContinuousLinearMap $ translations_commute a

-- Merged_CylinderSobolevDerivatives

/-- Appending a direction indexes a derivative of the corresponding underlying derivative field. -/
def derivativeIndex (i : Fin 4) (w : SobolevWord q) : SobolevWord $ q + 1 :=
  ⟨⟨w.1.val + 1, by omega⟩, snoc w.2 i⟩

section
variable {p q : ℕ} (h : q ≤ p)
def restrictIndex (w : SobolevWord q) : SobolevWord p :=
  ⟨⟨w.1, by omega⟩, w.2⟩

def restrictOperator : SobolevSpace p →L[ℝ] SobolevSpace q :=
  ((compRightL ℝ _ $ restrictIndex h).comp $ arrayOperator p).codRestrict
    (sobolevSubspace q).toSubmodule fun u ↦ mem_iInf.mpr fun e ↦ word_hasDerivAt u (by omega) e.2.1 e.2.2

variable (u : SobolevSpace p)
@[simp] theorem value_restrictOperator :
    value (restrictOperator h u) = value u := rfl

theorem restrictOperator_bound :
    ‖restrictOperator h u‖ ≤ norm u :=
  pi_norm_comp_le u.val _

@[simp] theorem restrictOperator_comp {r} (hqp : q ≤ p) (hrq : r ≤ q) u :
    restrictOperator hrq (restrictOperator hqp u) = restrictOperator (hrq.trans hqp) u := rfl

end
theorem restrict_wordAtLevel {s p n} (h : p ≤ q) (hs : n+q ≤ s)
    (w : Fin n → Fin 4) u :
    restrictOperator h (wordAtLevel q n w hs u) =
      wordAtLevel p n w (by omega) u := rfl

/-- Exact external-word expansion of the actual Gevrey Sobolev sum. -/
def truncateOperator q : SobolevSpace (q + 1) →L[ℝ] SobolevSpace q :=
  restrictOperator $ le_succ q

/-- A coordinate derivative is a bounded map from H^(q+1) to H^q. -/
def derivativeOperator q (i : Fin 4) :
    SobolevSpace (q + 1) →L[ℝ] SobolevSpace q :=
  ((compRightL ℝ _ $ derivativeIndex i).comp $ arrayOperator $ q + 1).codRestrict
    (sobolevSubspace q).toSubmodule fun u ↦ mem_iInf.mpr fun e ↦ (word_hasDerivAt u (by omega) (snoc e.2.1 i) e.2.2).congr_deriv $ congrArg (u.val ⟨_, ·⟩) $ cons_snoc_eq_snoc_cons ..

/-- Truncation is contractive in the complete derivative-array norm. -/
theorem truncateOperator_bound  u :
    ‖truncateOperator q u‖ ≤ norm u :=
  restrictOperator_bound ..

/-- One coordinate derivative has operator bound one between successive Sobolev levels. -/
theorem derivativeOperator_bound  i  u :
    ‖derivativeOperator q i u‖ ≤ norm u :=
  pi_norm_comp_le u.val _

/-- Truncation leaves the underlying L² field unchanged. -/
@[simp]
theorem value_truncateOperator u :
    value (truncateOperator q u) = value u := rfl

/-- The derivative operator really differentiates the underlying L² translation orbit. -/
theorem derivativeOperator_hasDerivAt  i  u :
    HasDerivAt (fun t ↦ translation (translationPath (standardDirection i) t)
      $ value u) (value $ derivativeOperator q i u) 0 :=
  (word_hasDerivAt u q.succ_pos elim0 i).congr_deriv $ congrArg (u.val ⟨_, ·⟩) $ funext $ forall_fin_one.2 rfl

/-- A genuine full-depth strong derivative jet reconstructed from a Sobolev array. -/
def toJet : SpatialJet standardDirection q $ value u :=
  choice $ by
    clear e J
    induction q
    exact ⟨.zero _⟩
    rename_i q ih
    exact ⟨.succ _ (fun i ↦ choice $ ih $ derivativeOperator q i u) (derivativeOperator_hasDerivAt · u)⟩

/-- Reconstructing a jet preserves each genuine derivative coordinate. -/
theorem toJet_word (hn : n ≤ q)  w :
    (toJet u).word w = word u hn w :=
  word_of_value_eq _ u (value_ofJet ..) hn hn w

theorem sumNorm_ofJet {f} (J : SpatialJet standardDirection q f) :
    sumNorm (ofJet J) = J.sobolevNorm := by
  rw [sumNorm, Fintype.sum_sigma, sobolevNorm_eq_sum_words, ← sum_univ_eq_sum_range]
  rfl

theorem sumNorm_eq_jet : sumNorm u = (toJet u).sobolevNorm :=
  (congrArg sumNorm (value_injective $ value_ofJet $ toJet u).symm).trans $ sumNorm_ofJet _

variable {K E} [TopologicalSpace K] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem continuous_of_wordCompositions
    (A : K → CLM E (SobolevSpace q))
    (hA : ∀ w, Continuous fun t ↦ (wordOperator w).comp $ A t) :
    Continuous A :=
  (sobolevSubspace q).toSubmodule.subtypeₗᵢ.postcomp.isometry.comp_continuous_iff.mp $
    (piEquivL ℝ E _).continuous.comp $ continuous_pi hA

theorem continuous_of_valueComposition {A : K → CLM E (SobolevSpace 0)} (hA : Continuous fun t ↦ (valueOperator 0).comp $ A t) : Continuous A := by
  apply continuous_of_wordCompositions
  rintro ⟨⟨_ | n, hn⟩, w⟩
  cases Subsingleton.elim w elim0
  exact hA
  omega

theorem continuous_of_value_and_derivatives q {A : K → CLM E (SobolevSpace $ q+1)} (hA : Continuous fun t ↦ (valueOperator $ q+1).comp $ A t) (hD : ∀ i, Continuous fun t ↦ (derivativeOperator q i).comp $ A t) :
    Continuous A := by
  apply continuous_of_wordCompositions
  rintro ⟨⟨_ | n, hn⟩, w⟩
  cases Subsingleton.elim w elim0
  exact hA
  refine ((hD $ w $ last n).const_clm_comp $ wordOperator ⟨⟨n, by omega⟩, init w⟩).congr fun t ↦ ext fun u ↦ ?_
  change (A t u).val _ = _
  simp [derivativeIndex]
  rfl

end EulerCylinderSobolevSpace
open EulerCylinderSobolevSpace

-- Merged_GaussianHeatSmoothing
namespace EulerGaussianCylinderHeat
open LinearMap Filter Eventually
open IsLinearMap hiding map_add map_smul
variable (a : LiftTangent) (f : LiftL2)
def lineOrbit x :=
  translation (translationPath a x) f

@[fun_prop] theorem lineOrbit_continuous :
    Continuous $ lineOrbit a f :=
  (translation_continuous f).comp $ by
    unfold translationPath coveringMap
    fun_prop

variable {μ : Measure ℝ} {k : ℝ → ℝ} (hk : Integrable k μ) (r : ℝ) (v : NNReal)
include hk in
theorem kernelOrbit_integrable :
    Integrable (fun x ↦ k x • lineOrbit a f (r * x)) μ :=
  hk.smul_bdd ‖f‖ (by fun_prop) $ of_forall $ by simp [lineOrbit]

theorem lineOrbit_integrable [IsFiniteMeasure μ] :
    Integrable (lineOrbit a f) μ := by
  simpa using kernelOrbit_integrable a f (integrable_const 1) 1

theorem kernelIntegral_norm_le :
    ‖∫ x, k x • lineOrbit a f (r * x) ∂μ‖ ≤ (∫ x, ‖k x‖ ∂μ) * norm f :=
  le_of_le_of_eq (norm_integral_le_integral_norm _) $ by simp [norm_smul, lineOrbit, integral_mul_const]

def kernelOperator :
    CLEnd LiftL2 :=
  mkContinuous
    ⟨⟨fun f ↦ ∫ x, k x • lineOrbit a f _ ∂μ, fun f g ↦ by
        simpa [lineOrbit] using integral_add (kernelOrbit_integrable a f hk r) $ kernelOrbit_integrable a g hk r⟩, fun c f ↦ by
        simp [lineOrbit, smul_comm _ c, integral_smul]⟩
    _ fun f ↦ kernelIntegral_norm_le ..

def lineHeat v f :=
  ∫ x, lineOrbit a f x ∂gaussianReal 0 v

theorem lineHeat_norm_le :
    ‖lineHeat a v f‖ ≤ norm f :=
  le_of_le_of_eq (norm_integral_le_integral_norm _) $ by simp [lineOrbit]

def lineHeatOperator :=
  (kernelOperator a (μ := gaussianReal 0 v) (integrable_const 1) 1).copy
    (lineHeat a v) $ by
      ext
      simp [kernelOperator, lineHeat]

theorem lineHeat_translation b :
    translation b (lineHeat a v f) = lineHeat a v (translation b f) := by
  simp [lineHeat, lineOrbit, ← LinearIsometry.integral_comp_comm, translation_add, add_comm]

/-- Fixed standard-Gaussian representation of every nonnegative-variance average. -/
theorem lineHeat_eq_standardGaussian :
    lineHeat a v f = ∫ x, lineOrbit a f (sqrt v * x) ∂gaussianReal 0 1 := by
  rw [lineHeat, ← integral_map (φ := (sqrt _ * ·)) (by fun_prop) $ by fun_prop, gaussianReal_map_const_mul]
  simp

def gaussianAbsMoment v := ∫ x : ℝ, abs x ∂gaussianReal 0 v

theorem gaussianAbsMoment_nonneg : 0 ≤ gaussianAbsMoment v :=
  integral_nonneg abs_nonneg
theorem gaussianId_integrable : Integrable (·) $ gaussianReal 0 1 :=
  memLp_one_iff_integrable.1 $ memLp_id_gaussianReal 1

def heatList (directions : List LiftTangent) (v : NNReal) (f : LiftL2) :=
  match directions with
  | [] => f
  | a :: tail => lineHeat a v $ heatList tail v f

theorem heatList_linear directions v :
    IsLinearMap ℝ (heatList directions v) := by
  induction directions
  exact id.isLinear
  exact ((lineHeatOperator ..).toLinearMap.comp $ mk' _ ‹_›).isLinear

theorem heatList_norm_le directions :
    ‖heatList directions v f‖ ≤ norm f := by
  induction directions
  rfl
  exact le_trans (lineHeat_norm_le ..) ‹_›

theorem heatList_lineHeat_commute directions w :
    heatList directions v (lineHeat a w f) = lineHeat a w (heatList directions v f) :=
  directions.rec rfl fun b tail ih ↦ by
    simp [heatList, ih]
    exact ((lineHeatOperator ..).integral_comp_comm $ lineOrbit_integrable ..).symm.trans $ by
      simp [lineOrbit, lineHeatOperator, ← lineHeat_translation]
      rfl

theorem lineHeat_joint_continuous :
    Continuous fun p : NNReal × LiftL2 ↦ lineHeatOperator a p.1 p.2 :=
  continuous_prod_of_continuous_lipschitzWith' _ _ (fun v ↦
    AddMonoidHomClass.lipschitz_of_bound (lineHeatOperator ..) 1 fun f ↦ by simp [lineHeatOperator, lineHeat_norm_le])
    fun f ↦ by
      simp [lineHeatOperator, lineHeat_eq_standardGaussian]
      apply continuous_of_dominated (bound := fun _ ↦ norm f)
      intro
      fun_prop
      simp_all [lineOrbit]
      simp
      filter_upwards
      fun_prop

def cylinderDirections := List.ofFn standardDirection

def cylinderHeat (v : NNReal) : CLEnd LiftL2 :=
  (mk' _ $ heatList_linear cylinderDirections v).mkContinuous 1
    fun f ↦ by simpa using heatList_norm_le ..

theorem cylinderHeat_semigroup v w f :
    cylinderHeat v (cylinderHeat w f) = cylinderHeat (v+w) f := by
  simp [cylinderHeat]
  exact cylinderDirections.rec rfl fun a tail ih ↦ by
    simp [heatList, heatList_lineHeat_commute, ih]
    unfold lineHeat
    rw [← add_zero 0, ← gaussianReal_conv_gaussianReal, integral_conv $ lineOrbit_integrable ..]
    simp [lineOrbit, ← LinearIsometry.integral_comp_comm, translationPath, coveringMap, add_smul, translation_add]

theorem cylinderHeat_continuous : Continuous (cylinderHeat · f) := by
  simp [cylinderHeat]
  exact cylinderDirections.rec continuous_const fun a tail ih ↦ (lineHeat_joint_continuous a).comp $ continuous_id.prodMk ih

/-- An operator commuting with translations commutes with their Gaussian averages. -/
theorem cylinderHeat_commute (L : CLEnd LiftL2)
    (hL : ∀ b g, L (translation b g) = translation b (L g)) v :
    ∀ f, L (cylinderHeat v f) = cylinderHeat v (L f) := fun f ↦ by
  simp [cylinderHeat]
  exact cylinderDirections.rec rfl fun a tail ih ↦ (L.integral_comp_comm $ lineOrbit_integrable ..).symm.trans $ by simp [heatList, lineHeat, lineOrbit, hL, ← ih]

theorem cylinderHeat_translation v a f :
    cylinderHeat v (translation a f) = translation a (cylinderHeat v f) :=
  symm (cylinderHeat_commute (translation a).toContinuousLinearMap (translations_commute a) v f)

theorem stein' {a f g} (hD : HasDerivAt (lineOrbit a f) g 0) :
    √v • lineHeatOperator a v g = ∫ x, x • lineOrbit a f (√v * x) ∂gaussianReal 0 1 := by
  simpa [integral_gaussianReal_eq_integral_smul, ← integral_smul, smul_smul, mul_comm, integral_neg, lineOrbit, lineHeatOperator, lineHeat_eq_standardGaussian] using integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (L := .lsmul ℝ ℝ) (u' := fun x ↦ -x * gaussianPDFReal 0 1 x)
    (fun x _ ↦ by
        convert! ((hasDerivAt_pow 2 x).neg.div_const 2).exp.const_mul (sqrt $ 2*π)⁻¹ using 1
        all_goals simp [gaussianPDFReal, funext_iff]
        ring)
    (fun x _ ↦ (translation_hasDerivAt_all hD _).scomp x $ hasDerivAt_const_mul √v)
    (by simpa [smul_smul, lineOrbit] using kernelOrbit_integrable a g ((integrable_gaussianPDFReal 0 1).const_mul √v) √v)
    (kernelOrbit_integrable a f (by simpa [mul_comm, gaussianReal, integrable_withDensity_iff_integrable_smul', measurable_gaussianPDF, gaussianPDF_lt_top] using gaussianId_integrable) √v)
    $ kernelOrbit_integrable a f (integrable_gaussianPDFReal 0 1) √v

open List
/-- The actual heat average gains all four first derivatives with a uniform parabolic bound. -/
theorem cylinderHeat_one_derivative {v} (hv : 0 < v) f i :
    ∃ g,
      HasDerivAt (lineOrbit (standardDirection i) $ cylinderHeat v f) g 0 ∧
      norm g ≤ gaussianAbsMoment 1 / √v * norm f := by
  have ha : standardDirection i ∈ cylinderDirections := mem_ofFn.mpr ⟨i, rfl⟩
  dsimp [cylinderHeat]
  generalize standardDirection i = a, cylinderDirections = directions at *
  induction directions
  cases ha
  rename_i tail ih
  cases ha
  refine ⟨_, (closedDerivativeGraph a).isClosed'.mem_of_tendsto (((lineHeatOperator ..).prod $
    (√v)⁻¹ • kernelOperator a gaussianId_integrable √v).continuous.continuousAt.tendsto.comp $ mollify_tendsto _) $ .of_forall fun n ↦ ?_, le_trans ?_ $ mul_le_mul_of_nonneg_left (heatList_norm_le f v tail) $
    by positivity [gaussianAbsMoment_nonneg 1]⟩
  have hD := ((((mollify_orbit_contDiff ..).comp $ coordinateEquiv.symm.contDiff.comp $ contDiff_id.smul contDiff_const).differentiable nofun :
    Differentiable ℝ $ lineOrbit a $ mollify n $ heatList tail v f) 0).hasDerivAt
  have := ((lineHeatOperator a v).hasFDerivAt.comp_hasDerivAt 0 hD).congr_of_eventuallyEq $ .of_forall fun t ↦ lineHeat_translation ..
  rwa [← inv_smul_smul₀ (by positivity : √v ≠ 0) $ lineHeatOperator _ _ _, stein' v hD] at this
  simp [norm_smul, div_eq_inv_mul, mul_assoc, abs_of_nonneg]
  gcongr
  apply kernelIntegral_norm_le
  rename_i hat
  rcases ih hat with ⟨g, hg, hgb⟩
  exact ⟨_, ((lineHeatOperator ..).hasFDerivAt.comp_hasDerivAt 0 hg).congr_of_eventuallyEq $ .of_forall fun t ↦ lineHeat_translation .., le_trans (lineHeat_norm_le ..) hgb⟩

-- Merged_StrongOperatorDerivative
-- Merged_CylinderHeatEquation

/-- Real-time extension of the cylinder heat semigroup. -/
def realCylinderHeat (t : ℝ) := cylinderHeat t.toNNReal

/-- The actual cylinder heat generator at positive variance is one half of the Laplacian. -/
def arrayLaplacian u  :=
  ∑ i : Fin 4, word u le_rfl (fun _ : Fin 2 ↦ i)

theorem realCylinderHeat_generator_pos u {t} (ht : 0 < t) :
    HasDerivAt (realCylinderHeat · (value u))
      ((1/2 : ℝ) • realCylinderHeat t (arrayLaplacian u)) t := by
  have hg {a f g h} (hD : HasDerivAt (lineOrbit a f) g 0) (hDD : HasDerivAt (lineOrbit a g) h 0) :
      HasDerivAt (lineHeatOperator a ·.toNNReal f) ((1/2 : ℝ) • lineHeatOperator a t.toNNReal h) t := by
    have hs s : √s.toNNReal = √s := by simp only [sqrt, toNNReal_coe]
    refine (((hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F' := fun r x ↦ x • lineOrbit ..) univ_mem
      (.of_forall (kernelOrbit_integrable a f (integrable_const 1) · |>.1)) (kernelOrbit_integrable a f (integrable_const 1) _)
      (kernelOrbit_integrable a g gaussianId_integrable _).1
      (.of_forall $ by simp [norm_smul, lineOrbit]) (gaussianId_integrable.norm.mul_const ‖g‖)
      $ .of_forall fun x r _ ↦ by simpa [lineOrbit, comp_def] using (translation_hasDerivAt_all hD _).scomp r $ hasDerivAt_mul_const x).2.scomp t $ hasDerivAt_sqrt ht.ne').congr_deriv ?_).congr_of_eventuallyEq $ .of_forall fun s ↦ by
        simp [lineHeatOperator, lineHeat_eq_standardGaussian, hs, -coe_toNNReal']
    rw [← hs, ← stein' _ hDD, smul_smul, hs]
    field_simp
  have hs l {a g h} hD : HasDerivAt (lineOrbit a $ heatList l t.toNNReal g) (heatList l t.toNNReal h) 0 :=
    l.rec hD fun b tail ih ↦ ((lineHeatOperator ..).hasFDerivAt.comp_hasDerivAt 0 ih).congr_of_eventuallyEq $ .of_forall fun t ↦ lineHeat_translation ..
  have key (l : List _) : HasDerivAt (heatList (l.map standardDirection) ·.toNNReal $ value u)
      ((1/2 : ℝ) • heatList (l.map standardDirection) t.toNNReal (l.map fun i ↦ word u le_rfl ![i, i]).sum) t := by
    induction l
    simp [heatList, hasDerivAt_const]
    rename_i i l ih
    refine (hasDerivAt_iff_tendsto_slope.2 $ ((hg (hs (l.map standardDirection) $ word_hasDerivAt u two_pos elim0 i)
        $ hs _ $ word_hasDerivAt u one_lt_two _ i).tendsto_slope.add $ ((lineHeat_joint_continuous $ standardDirection i).tendsto _).comp $ continuous_real_toNNReal.continuousWithinAt.tendsto.prodMk_nhds ih.tendsto_slope).congr fun s ↦ by
          simp [slope, ← smul_add, value, emptyWord]
          rfl).congr_deriv ?_
    rw [map_smul, ← smul_add, ← map_add, ← (heatList_linear ..).1]
    rfl
  simpa only [realCylinderHeat, cylinderHeat, mkContinuous_apply, mk'_apply, cylinderDirections, arrayLaplacian, ofFn_eq_map, sum_univ_def, Matrix.vecCons_const, Matrix.vec_single_eq_const] using key $ finRange 4

end EulerGaussianCylinderHeat

-- Merged_CylinderReflection
namespace EulerCylinderReflection

/-! The actual joint spatial and angular reflection on cylinder L² fields. -/

open Lp Measure

/-- Joint negation of the spatial and periodic coordinates preserves cylinder measure. -/
theorem measurePreserving_reflection :
    MeasurePreserving (-·) liftMeasure $ liftMeasure := (measurePreserving_neg volume).prod
    $ measurePreserving_neg volume

/-- Pullback by joint spatial and angular reflection, as an actual L² isometry. -/
def reflection : LIsom LiftL2 LiftL2 :=
  compMeasurePreservingₗᵢ ℝ (-·) $ measurePreserving_reflection

/-- The L² reflection is represented by literal composition with negation. -/
theorem reflection_ae f :
    reflection f =ᵐ[liftMeasure] fun x ↦ f $ -x :=
  coeFn_compMeasurePreserving f _

/-- Reflecting twice is the identity on the actual L² field. -/
@[simp] theorem reflection_involutive  f :
    reflection (reflection f) = f :=
  ext $ by simp [reflection, ← AEEqFun.compMeasurePreserving_comp]

/-- Reflection reverses translations in every spatial or angular direction. -/
theorem reflection_translation  a  f :
    reflection (translation a f) = translation (-a) (reflection f) :=
  ext $ by simp [reflection, translation, ← AEEqFun.compMeasurePreserving_comp, comp_def, add_comm]

end EulerCylinderReflection

namespace EulerSobolevConvolution

variable {ι} [Fintype ι] {A B : ℕ → ℝ} {dA dB : ι → ℕ → ℝ} (n)
  (hA : ∀ k, A (k+1) = ∑ i, dA i k) (hB : ∀ k, B (k+1) = ∑ i, dB i k)
include hA hB

theorem product_step  C :
    ∑ i, (C * leibnizConvolution A (dB i) n + C * leibnizConvolution (dA i) B n) =
      C * leibnizConvolution A B (n+1) := by
  rw [leibnizConvolution_succ]
  simp [leibnizConvolution, hA, hB, mul_add, mul_sum, sum_mul, sum_add_distrib]
  congr 1
  all_goals exact sum_comm

theorem commutator_step  C :
    ∑ i, (C * commutatorConvolution A (dB i) n + C * leibnizConvolution (dA i) B n) =
      C * commutatorConvolution A B (n+1) := by
  simp [commutatorConvolution, mul_sub, sub_add_eq_add_sub,
    product_step n hA hB, ← mul_sum, ← hB]

end EulerSobolevConvolution
