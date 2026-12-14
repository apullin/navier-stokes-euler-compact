import Euler.PacketPiola
import PDE.Sobolev.SobolevPointEvaluation
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Packet jets and the profile recursion

Space-time value/derivative jets of the packet operators, sliced and pressure jets, the
recursive packet profile with its forcing, cancellation and residual, gained mild solutions, and
the local Euler correction.
-/

open ContinuousLinearMap EulerFiniteGrades EulerSmoothLimit
open scoped ContDiff Topology
set_option maxHeartbeats 1600000

variable {E T : Type*} [NormedAddCommGroup E] [TopologicalSpace T]
noncomputable section

-- Merged_PacketPointJets
namespace EulerPacketPointJets

/-! The linear and bilinear packet operators on actual space-time value/derivative jets. -/

open InnerProductSpace Finset Prod HasFDerivAt

abbrev Domain := ℝ × (Space × ℝ)
abbrev Jet E [NormedAddCommGroup E] [NormedSpace ℝ E] := E × CLM Domain E
abbrev VectorJet := Jet Space
abbrev ScalarJet := Jet ℝ

def timeDirection : Domain := (1, 0, 0)
def angleDirection : Domain := (0, 0, 1)

def spatialInjection : CLM Space Domain :=
  ContinuousLinearMap.prod 0 $ (ContinuousLinearMap.id ℝ Space).prod 0

attribute [local simp] LinearMap.ext_iff add_smul smul_smul inner_add_right inner_smul_right add_add_add_comm mul_comm

def linearPart (M : CLEnd Space) : LinMap VectorJet Space where
  toFun J := J.2 timeDirection + M J.1
  map_add' := by simp
  map_smul' := by simp

def slowPressure (FInv : CLEnd Space) : LinMap ScalarJet Space where
  toFun J := FInv.adjoint $ (toDual ℝ Space).symm $ J.2.comp spatialInjection
  map_add' := by simp
  map_smul' := by simp

def fastPressure (m : Space) : LinMap ScalarJet Space where
  toFun J := J.2 angleDirection • m
  map_add' := by simp
  map_smul' := by simp

def slowAdvection (FInv : CLEnd Space) : LinMap VectorJet (LinMap VectorJet Space) where
  toFun J :=
    { toFun := fun K ↦ K.2 (spatialInjection $ FInv J.1)
      map_add' := by simp
      map_smul' := by simp }
  map_add' := by simp
  map_smul' := by simp

def fastAdvection (m : Space) : LinMap VectorJet (LinMap VectorJet Space) where
  toFun J :=
    { toFun := fun K ↦ inner ℝ m J.1 • K.2 angleDirection
      map_add' := by simp
      map_smul' := by simp }
  map_add' := by simp
  map_smul' := by simp

variable [NormedSpace ℝ E]
def fieldSum M κ (u : ℕ → Domain → E) z :=
  evaluate M κ (u · z)

variable {m} (J K : VectorJet)

def nonlinearGrade M p FInv m u :=
  convolution M (slowAdvection FInv) u u p + convolution M (fastAdvection m) u u (p+1)

def history p (u : ℕ → VectorJet) previousCorrector i :=
  if i<p then u i else if i=p then previousCorrector else 0

-- Merged_PacketJetAssembly
-- Merged_PacketLowGrades
-- Merged_PacketRecursionAlgebra
-- Merged_PacketSlicedJets

abbrev SpatialDomain := Space × ℝ

variable (v : E) (D : CLM SpatialDomain E) (s) (f : Domain → E) (z : Domain)

def joinDerivative : CLM Domain E :=
  (fst ℝ ℝ SpatialDomain).smulRight v+comp D (snd ℝ ℝ SpatialDomain)

theorem joinDerivative_apply h :
    joinDerivative v D h=h.1 • v+D h.2 := rfl

def slicedJet : Jet E :=
  (f z, joinDerivative (derivWithin (f ⟨·,z.2⟩) s z.1)
    $ fderiv ℝ (f ⟨z.1,·⟩) z.2)

-- Merged_PacketPressureJet
variable (p : Domain → ℝ) (z : Domain)
def pressureJet : ScalarJet :=
  (p z, joinDerivative 0 $ fderiv ℝ (p ⟨z.1,·⟩) z.2)

attribute [local simp] joinDerivative slicedJet pressureJet spatialInjection angleDirection timeDirection fieldSum evaluate mk_zero_zero fderiv_fun_add fst_sum snd_sum fastAdvection

theorem fastAdvection_tangent_left (hJ : inner ℝ m J.1=0) : fastAdvection m J K=0 := by
  simp_all

theorem fastAdvection_angleConstant_right (hK : K.2 angleDirection=0) : fastAdvection m J K=0 := by
  simp_all

theorem slicedJet_space  v :
    (slicedJet s f z).2 (spatialInjection v)=fderiv ℝ (f ⟨z.1,·⟩) z.2 (v,0) := by
  simp

theorem slicedJet_angle :
    (slicedJet s f z).2 angleDirection=fderiv ℝ (f ⟨z.1,·⟩) z.2 (0,1) := by
  simp

theorem slicedJet_time_eq  v
    (hs : UniqueDiffWithinAt ℝ s z.1) (ht : HasDerivWithinAt (f ⟨·,z.2⟩) v s z.1) :
    (slicedJet s f z).2 timeDirection=v := by
  simp [ht.derivWithin hs]

theorem pressureJet_space  v :
    (pressureJet p z).2 (spatialInjection v)=fderiv ℝ (p ⟨z.1,·⟩) z.2 (v,0) := by
  simp

theorem pressureJet_angle :
    (pressureJet p z).2 angleDirection=fderiv ℝ (p ⟨z.1,·⟩) z.2 (0,1) := by
  simp

theorem pressureJet_fieldSum  M  κ  p z
    (hp : ∀ n ≤ M, DifferentiableAt ℝ (p n ⟨z.1,·⟩) z.2) :
    pressureJet (fieldSum M κ p) z=evaluate M κ fun n ↦ pressureJet (p n) z := by
  have := (fun_sum fun n hn ↦ (hp n $ mem_range_succ_iff.1 hn).hasFDerivAt.fun_const_smul $ κ^n).fderiv
  ext
  all_goals simp_all

-- Merged_PacketSlicedAssembly
variable (N n)
theorem slicedJet_zero'  z : slicedJet s (0 : Domain → E) z=0 := by
  simp

theorem pressureJet_zero  z : pressureJet (0 : Domain → ℝ) z=0 := by
  simp

theorem pressureJet_assemble u c  z (hu : ∀ i ≤ N, DifferentiableAt ℝ (u i ⟨z.1,·⟩) z.2) (hc : ∀ i ≤ N, DifferentiableAt ℝ (c i ⟨z.1,·⟩) z.2) :
    pressureJet (assemble N u c n) z=
      assemble N (fun i ↦ pressureJet (u i) z) (fun i ↦ pressureJet (c i) z) n := by
  unfold assemble shiftUp truncate
  repeat' split
  all_goals simp_all

-- Merged_PacketSlicedResidual
/-! Exact residual expansion with genuine derivatives within the prescribed time interval. -/

def slicedMomentumResidual s (κ : ℝ) FInv M m u p z :=
  linearPart M (slicedJet s u z)+slowPressure FInv (pressureJet p z)+
    κ⁻¹ • fastPressure m (pressureJet p z)+
    slowAdvection FInv (slicedJet s u z) (slicedJet s u z)+
    κ⁻¹ • fastAdvection m (slicedJet s u z) (slicedJet s u z)

end EulerPacketPointJets

-- Merged_PacketTailBound
namespace EulerPacketTailBound

open Finset

-- Merged_PacketExponentialTail

/-! The source's exponential tail follows quantitatively from its polynomial grade base. -/

theorem grade_ratio_le_half (k B : ℝ) (hk : 4 ≤ k) (hB : B ≤ k^(1/100 : ℝ)) :
    B/k ≤ 1/2 := by
  field_simp
  linarith [le_trans hB $ add_sub_cancel 1 k ▸ rpow_one_add_le_one_add_mul_self (by linarith) (by norm_num) (by norm_num)]

variable (q : ℝ) (hq : 0 ≤ q) (hqhalf : q ≤ 1/2)
include hq hqhalf
theorem sum_geometric_le_two  N :
    (∑ i ∈ range N, q^i) ≤ 2 :=
  by grw [hqhalf, sum_geometric_two_le]

theorem sum_geometric_Ico_le a b :
    (∑ i ∈ Ico a b, q^i) ≤ 2*q^a := by
  simp [sum_Ico_eq_sum_range, pow_add, ← mul_sum]
  grw [sum_geometric_le_two q hq hqhalf]
  linarith

end EulerPacketTailBound

-- Merged_PacketFiniteFrequencyBounds
namespace EulerPacketFiniteFrequency
open Real

/-! Frequency guards turn the finite geometric remainder into fixed polynomial bounds. -/

theorem fourth_power_le_frequency (k B : ℝ) (hk : 1 ≤ k) (hB0 : 0 ≤ B)
    (hB : B ≤ k^(1/100 : ℝ)) : B^4 ≤ k := by
  grw [hB, ← rpow_mul_natCast, rpow_le_self_of_one_le hk]
  all_goals linarith

theorem normalized_low_high_le (k B C1 C2 : ℝ) (hk : 2 ≤ k) (hC2 : 0 ≤ C2)
    (hB4 : B^4 ≤ k) :
    k*(k⁻¹*C1+k⁻¹^2*C2+2*B*(k⁻¹*B)^3) ≤ C1+C2+1 := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hk hC2]

theorem remainder_low_high_le (k B C2 : ℝ) (hk : 0 < k) (hB4 : B^4 ≤ k) :
    k⁻¹^2*C2+2*B*(k⁻¹*B)^3 ≤ (C2+2)/k^2 := by
  field_simp
  linarith

end EulerPacketFiniteFrequency

-- Merged_PacketTriangular
-- Merged_PacketKnownGrade

-- Merged_HilbertProductSubspaceRetraction
namespace EulerHilbertProductSubspace
open ClosedSubmodule PiLp

variable {ι : Type*} [Fintype ι]
  [InnerProductSpace ℝ E] [CompleteSpace E]

variable (S : ClosedSubmodule ℝ $ ι → E)
def retraction : CLM (ι → E) S :=
  let he := (continuousLinearEquiv 2 ℝ fun _ : ι ↦ E).symm
  let H := S.mapEquiv he
  ((he.symm.toContinuousLinearMap.comp H.toSubmodule.subtypeL).codRestrict
    S.toSubmodule $ by simp [← mem_mapEquiv_iff]).comp $
      H.toSubmodule.orthogonalProjectionOnto.comp he.toContinuousLinearMap

@[simp] theorem retraction_subtype {u : S} :
    retraction S u = u :=
  Subtype.ext $ congrArg (continuousLinearEquiv 2 ℝ fun _ ↦ E) $ Submodule.starProjection_eq_self_iff.2 $ (mem_mapEquiv_iff' ..).2 u.2

end EulerHilbertProductSubspace

open Filter Fin MeasureTheory EulerLpCylinderTranslation EulerLiftedGradientSpace EulerMetricTransport EulerCylinderSobolev EulerSpatialSobolevInverse EulerCylinderSobolevSpace EulerParameterWordGevrey EulerCylinderMollifier EulerMollifierRepresentative EulerStrongSmoothJet EulerVectorCylinder EulerSobolevCoefficientPressure EulerGeneralCylinderAlgebra EulerHilbertProductSubspace EulerTransportDerivatives Fintype EulerSobolevHeat EulerCylinderCoordinates
open scoped ENNReal

open EulerCylinderSmoothOrbit Classical
namespace EulerSobolevPointEvaluation
open Metric Finset
variable (u : SobolevSpace 3)

open scoped BoundedContinuousFunction

variable (x)
def pointEvaluation :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp boundedRepresentative

theorem pointEvaluation_eq u g (hg : Continuous g) (hrep : value u =ᵐ[liftMeasure] g) :
    pointEvaluation x u = g x := congrFun (Measure.eq_of_ae_eq ((representative_ae u).symm.trans hrep) (representative_continuous u) hg) x
end EulerSobolevPointEvaluation
open EulerSobolevPointEvaluation

namespace EulerSobolevL2Product
section
open Lp
variable {q} (hq : 3 ≤ q) (L : CLM Vector3 ℝ)

def scalarProductBilinear : SobolevSpace q →L[ℝ] CLEnd LiftL2 :=
  (((lsmul ℝ ℝ).comp L).holderL liftMeasure ∞ 2 2).comp
    $ (((LpSubmodule ℝ Vector3 2 _).subtype.comp (valueOperator q).toLinearMap).codRestrict (LpSubmodule ℝ Vector3 ∞ _) fun u ↦
    eLpNorm_exponent_top.trans_lt $ eLpNormEssSup_lt_top_of_ae_bound $ value_ae_bound hq u).mkContinuous (sobolevEmbeddingConstant q) fun u ↦ ENNReal.toReal_le_of_le_ofReal (by positivity [sobolevEmbeddingConstant_nonneg q]) $ by
    rw [eLpNorm_exponent_top]
    exact eLpNormEssSup_le_of_ae_bound $ value_ae_bound hq u

variable (u v)

def scalarProduct := scalarProductBilinear hq L u v

@[simp] theorem scalarProductBilinear_apply :
    scalarProductBilinear hq L u v = scalarProduct hq L u v := rfl

theorem scalarProduct_ae :
    scalarProduct hq L u v =ᵐ[liftMeasure] fun x ↦ L (value u x) • v x :=
  coeFn_holder ..

/-- The genuine sum of Hölder products has the pointwise product sum as its representative. -/
theorem sum_scalarProduct_ae {p q} (hq : 3 ≤ q) (L : Frame4) u {e f g}
    (hu : value u =ᵐ[liftMeasure] f) (he : value e =ᵐ[liftMeasure] g) (hg : LiftSmooth g) :
    (∑ i, scalarProduct hq (L i) u (value $ derivativeOperator p i e) : LiftL2)
      =ᵐ[liftMeasure] fun x ↦ ∑ i, L i (f x) • fieldDerivative (standardDirection i) g x := by
  apply (coeFn_finsetSum _ _).trans
  filter_upwards [hu, ae_all_iff.2 fun i ↦ (scalarProduct_ae hq (L i) u $ value $ derivativeOperator p i e).and $ translation_derivative_ae _ _ _ he hg $ derivativeOperator_hasDerivAt i e]
  intros
  simp_all

theorem scalarProduct_of_value_eq {p q} (hp : 3 ≤ p) (hq : 3 ≤ q)
    L u w
    (he : value u = value w) v :
    scalarProduct hp L u v = scalarProduct hq L w v :=
  ext $ (scalarProduct_ae ..).trans $ he ▸ (scalarProduct_ae ..).symm

theorem scalarProduct_translation a u v :
    scalarProduct hq L (sobolevTranslation q a u) (translation a v) =
      translation a (scalarProduct hq L u v) := by
  ext1
  filter_upwards [scalarProduct_ae ..,
    translation_ae .., translation_ae ..,
    translation_ae .., (measurePreserving_translation a).quasiMeasurePreserving.ae $ scalarProduct_ae ..] with x h1 h2 h3 h4 h5
  rw [h1, h3, h4, h5]
  exact congrArg (L · • _) h2
end

variable {q} (hq : 6 ≤ q) (L : CLM Vector3 ℝ) (hL : norm L ≤ 1)
include hL

theorem exists_sobolev_product (u v : SobolevSpace q) :
    ∃ p : SobolevSpace q,
      value p = scalarProduct (by omega) L u (value v) ∧
      norm p ≤ sobolevProductConstant q * norm u * norm v := by
  let V := valueOperator q
  let B := scalarProductBilinear (by omega : 3 ≤ q) L
  let M := sobolevMollifier q
  have key (T : CLM _ _) c y (h : ∀ y, SmoothOrbit (V y) → ∃ p, V p = T y ∧ norm p ≤ c * norm y) : ∃ p, V p = T y ∧ norm p ≤ c * norm y := by
    have hy := sobolevMollifier_tendsto y
    have hS n : SmoothOrbit $ V $ M n y := mollify_smoothOrbit ..
    choose P hP hP' using fun n ↦ h _ $ hS n
    have hb n m : dist (P n) (P m) ≤ c * dist (M n y) (M m y) := by
      obtain ⟨r, h1, k1⟩ := h (M n y - M m y) $ by simpa [SmoothOrbit] using (hS n).sub $ hS m
      rwa [dist_eq_norm, dist_eq_norm, show P n - P m = r from value_injective $ show V (P n - P m) = V r by simp [hP, h1]]
    rcases cauchySeq_tendsto_of_complete $ cauchySeq_iff_tendsto_dist_atTop_0.2 $ squeeze_zero (by simp) (fun _ ↦ hb ..) $ by simpa using (cauchySeq_iff_tendsto_dist_atTop_0.1 hy.cauchySeq).const_mul c with ⟨p, hp⟩
    exact ⟨p, tendsto_nhds_unique (((V.continuous.tendsto p).comp hp).congr hP) $ (T.continuous.tendsto y).comp hy, le_of_tendsto_of_tendsto' hp.norm (hy.norm.const_mul c) hP'⟩
  apply key ((B u).comp V) _ v
  intro y hy
  simpa [mul_right_comm] using key (B.flip $ V y) (sobolevProductConstant q * norm y) u fun x hx ↦ by
    rcases EulerCylinderSmoothOrbit.exists_smooth_representative _ hx with ⟨f, hf, hfu⟩
    rcases EulerCylinderSmoothOrbit.exists_smooth_representative _ hy with ⟨g, hg, hgv⟩
    have hfL j (hj : j ≤ q) w := (Lp.memLp _).ae_eq $ word_ae x hj w f hfu hf
    have := algebraConstant_nonneg q
    have := liftSobolevNorm_nonneg q g
    have hz : SmoothOrbit (B x $ V y) := by
      rw [← value_injective $ sobolev_value q _ hx]
      have he a : sobolevTranslation q (coveringMap a) (sobolev q _ hx) = retraction _ fun w ↦ wordDerivative standardDirection (translate · $ V x) w.2 a :=
        (retraction_subtype _).symm.trans $ congrArg _ $ funext fun w ↦ orbit_wordDerivative standardDirection translate_add hx w.2 a
      show ContDiff ℝ ∞ fun a ↦ translation _ _
      simp_rw [B, scalarProductBilinear_apply, ← scalarProduct_translation, he]
      exact (B.contDiff.comp $ (retraction $ sobolevSubspace q).contDiff.comp $ contDiff_pi.2 fun w ↦ wordDerivative_contDiff _ hx w.2).clm_apply hy
    refine ⟨sobolev q _ hz, sobolev_value q _ hz, le_trans (norm_le_sumNorm _) ?_⟩
    rw [sumNorm_eq_classical _ (fun z ↦ (L ∘ f) z • g z) ?_ fun z ↦ (postcomp_smooth L f hf z).smul $ hg z]
    grw [cylinder_Hq_scalar_vector_product (by omega) 3 _ g (postcomp_smooth L f hf) hg (fun _ hj ↦ postcomp_word_memLp hj L f hf hfL) fun j hj w ↦ (Lp.memLp _).ae_eq $ word_ae y hj w g hgv hg, postcomp_sobolevNorm_le q L hL f hf hfL, ← sumNorm_eq_classical x f hfu hf, sumNorm_le_card_norm, ← sumNorm_eq_classical y g hgv hg, sumNorm_le_card_norm]
    unfold sobolevProductConstant
    push_cast
    linarith
    simpa [B] using (scalarProduct_ae ..).trans $ hfu.comp₂ (L · • ·) hgv

variable (u v)

def productHq :=
  choose $ exists_sobolev_product hq L hL u v

@[simp] theorem productHq_value :
    value (productHq hq L hL u v) = scalarProduct (by omega) L u (value v) :=
  (choose_spec $ exists_sobolev_product hq L hL u v).1

theorem productHq_norm :
    ‖productHq hq L hL u v‖ ≤ sobolevProductConstant q * norm u * norm v :=
  (choose_spec $ exists_sobolev_product hq L hL u v).2

theorem productHq_ae :
    value (productHq hq L hL u v) =ᵐ[liftMeasure]
      fun x ↦ L (value u x) • value v x := by simp [scalarProduct_ae]

def productHqBilinear :
    SobolevSpace q →L[ℝ] CLEnd (SobolevSpace q) := by
  let V := valueOperator q
  have h u v : V (productHq hq L hL u v) = scalarProductBilinear _ L u (V v) := productHq_value ..
  refine (LinearMap.mk₂ ℝ (productHq hq L hL) ?_ ?_ ?_ ?_).mkContinuous₂ _ $ productHq_norm hq L hL
  all_goals
    intros
    apply (show Function.Injective V from value_injective)
    simp [h, -scalarProductBilinear_apply]

@[simp] theorem productHqBilinear_apply u v :
    productHqBilinear hq L hL u v = productHq hq L hL u v := rfl
end EulerSobolevL2Product
open EulerSobolevL2Product
namespace EulerSobolevTransport
def velocityComponents (κ : ℝ) (m : Vector3) : Fin 4 → CLM Vector3 ℝ :=
  cons (innerSL ℝ m) (κ • coordinate 3 ·)

/-- The scale-normalized lifted velocity coefficients have norm at most one. -/
theorem velocityComponents_norm κ m (hk' : abs κ ≤ 1) (hm : norm m ≤ 1) :
    ∀ i, ‖velocityComponents κ m i‖ ≤ 1 := by
  unfold velocityComponents
  exact cases (by simpa) fun j ↦ by simpa [norm_smul] using mul_le_one₀ hk' (norm_nonneg _) $ coordinate_norm_le 3 j

/-- These functionals recover exactly the four-dimensional transport direction. -/
theorem velocityComponents_direction κ m z :
    ∑ i, velocityComponents κ m i z • standardDirection i = transportDirection κ m z := by
  unfold velocityComponents transportDirection coordinate
  ext j
  fin_cases j
  all_goals simp [sum_univ_succ]

variable {q} (hq : 6 ≤ q) (L : Fin 4 → CLM Vector3 ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
def transportBilinear :
    SobolevSpace (q+1) →L[ℝ] SobolevSpace (q+1) →L[ℝ] SobolevSpace q :=
  ∑ i : Fin 4, (productHqBilinear hq _ $ hL i).bilinearComp
    (truncateOperator q) (derivativeOperator q i)

variable (u v : SobolevSpace $ q+1)
theorem transportBilinear_apply :
    transportBilinear hq L hL u v = ∑ i,
      productHq hq _ (hL i) (truncateOperator q u) (derivativeOperator q i v) := rfl

theorem transportBilinear_value :
    value (transportBilinear hq L hL u v) =
      ∑ i, scalarProduct (by omega) (L i)
        (truncateOperator q u) (value $ derivativeOperator q i v) :=
  transportBilinear_apply .. ▸ (map_sum (valueOperator q) _ _).trans $ sum_congr _ _ fun _ ↦ productHq_value ..

theorem transportBilinear_ae f g (hu : value u =ᵐ[liftMeasure] f) (hv : value v =ᵐ[liftMeasure] g) (hg : LiftSmooth g) :
    value (transportBilinear hq L hL u v) =ᵐ[liftMeasure]
      fun x ↦ ∑ i, L i (f x) • fieldDerivative (standardDirection i) g x :=
  transportBilinear_value .. ▸ sum_scalarProduct_ae _ _ _ hu hv hg

end EulerSobolevTransport

namespace EulerSobolevJointEvaluation

/-- The actual point-evaluation operators have a uniform bound independent of the spatial point. -/
theorem pointEvaluation_norm_le x :
    ‖pointEvaluation x‖ ≤ sobolevEmbeddingConstant 3 :=
  (pointEvaluation x).opNorm_le_bound (sobolevEmbeddingConstant_nonneg 3)
    fun u ↦ representative_bound u x

end EulerSobolevJointEvaluation

open Finset EulerSobolev EulerJetProductBounds EulerPacketWeights EulerH6Pressure EulerH6Nonlinear EulerWeightedConvolution EulerRealCylinder EulerPressureJetIdentities EulerSmoothInequalityTransfer RealInnerProductSpace

/-- Assemble the four cylinder-velocity components. -/
def velocityMap (L : Fin 4 → CLM Vector3 ℝ) : CLM Vector3 (Domain 4) :=
  (EuclideanSpace.equiv _ _).symm.toContinuousLinearMap.comp $ pi L

@[simp] theorem velocityMap_apply L z i :
    velocityMap L z i = L i z := rfl

namespace EulerH6Nonlinear
/-- Finite weighted sums of jet norms agree with the corresponding classical block sums. -/
theorem block_sum_eq_classical {s q N} (u : SobolevSpace s) (h : N+q ≤ s) {a : ℕ → ℝ}
    f (hrep : value u =ᵐ[liftMeasure] f)
    (hf : LiftSmooth f) :
    (∑ n ∈ range (N+1), a n * blockNorm (toJet u) q n) =
      ∑ n ∈ range (N+1), a n * wordSobolevNorm q n f := by
  simp (disch := grind) [blockNorm_wordSum, wordSobolevNorm, sumNorm_eq_classical _ _ (wordAtLevel_ae q _ _ _ u f hrep hf) $ iteratedFieldDerivative_smooth _ f hf]

end EulerH6Nonlinear

theorem continuous_block_sum {s q N} (h : N+q ≤ s) (a : ℕ → ℝ) :
    Continuous fun u : SobolevSpace s ↦
      ∑ n ∈ range (N+1), a n * blockNorm (toJet u) q n :=
  continuous_finsetSum _ fun n hn ↦ .const_mul (by
    simp (disch := grind) [blockNorm_wordSum]
    have := continuous_sumNorm
    fun_prop) _

namespace EulerSobolevGevreyOperators
variable {s : ℕ}
theorem blockNorm_unique {s t q n f g}
    {J : SpatialJet standardDirection s f}
    (K : SpatialJet standardDirection t g)
    (hfg : f=g) (hs : n+q ≤ s) (ht : n+q ≤ t) :
    blockNorm J q n = blockNorm K q n := by
  simp (disch := grind) [blockNorm, levelNorm_eq_words, SpatialJet.word_unique J K hfg]

theorem weightedNorm_add_le q N (hN : N+q ≤ s) ρ (hr' : 0 < ρ)
    (u v : SobolevSpace s) :
    weightedNorm q N ρ (u+v) ≤ weightedNorm q N ρ u + weightedNorm q N ρ v :=
  by
  unfold weightedNorm weight
  simp [← mul_add, ← sum_add_distrib]
  gcongr
  exact le_of_eq_of_le (blockNorm_unique _ rfl (by grind) $ by grind) $ blockNorm_add_le

theorem weightedNorm_sum_le {ι} q N (hN : N+q ≤ s) ρ (hr' : 0 < ρ)
    S (u : ι → SobolevSpace s) :
    weightedNorm q N ρ (∑ i ∈ S, u i) ≤ ∑ i ∈ S, weightedNorm q N ρ (u i) :=
  le_sum_of_subadditive _ (by simp (disch := grind) [weightedNorm, blockNorm_wordSum, sumNorm]) (weightedNorm_add_le q N hN ρ hr') S u

theorem weightedNorm_coefficient {A}
    {K : CoefficientJet standardDirection s A}
    q N (hN : N+q ≤ s) ρ (hr' : 0 < ρ) u :
    weightedNorm q N ρ (coefficientSobolevOperator K u) ≤
      weightedCoefficient K q N ρ * weightedNorm q N ρ u := by
  apply le_trans _ $ unshifted_product_sum ρ hr' N (fun _ ↦ coefficientBlock_nonneg K) fun _ ↦ blockNorm_nonneg _
  unfold weightedNorm weight
  gcongr
  simp (disch := grind) [blockNorm_unique (.multiply K $ toJet u) $ coefficientSobolevOperator_value .., multiply_blockNorm_bound]

theorem weightedNorm_product (hs : 6 ≤ s) N (hN : N+6 ≤ s)
    ρ (hr' : 0 < ρ) L (hL : norm L ≤ 1) u v :
    weightedNorm 6 N ρ (productHq hs L hL u v) ≤
      productConstant 3 * weightedNorm 6 N ρ u * weightedNorm 6 N ρ v := by
  have hW := continuous_block_sum hN $ weight ρ
  apply binary_le_of_smooth _ _ (hW.comp (productHqBilinear hs L hL).continuous₂) $ ((hW.comp continuous_fst).const_mul _).fun_mul $ hW.comp continuous_snd
  intro u v f g hu hv hf hg hfL hgL
  have hLf := postcomp_smooth L f hf
  dsimp
  erw [block_sum_eq_classical _ hN _ ((productHq_ae ..).trans $ (hu.fun_comp L).smul hv) fun x ↦ (hLf x).smul $ hg x, block_sum_eq_classical u hN f hu hf, block_sum_eq_classical v hN g hv hg]
  grw [product_wordSobolevNorm_bound 3 _ g hLf hg (fun j ↦ postcomp_word_memLp le_rfl L f hf fun r _ ↦ hfL r) hgL]
  simp_rw [mul_left_comm $ weight ρ _, ← mul_sum, mul_assoc]
  have := productConstant_nonneg 3
  grw [unshifted_product_sum ρ hr' N (wordSobolevNorm_nonneg 6 · _) (wordSobolevNorm_nonneg 6 · _)]
  unfold weight
  gcongr
  unfold wordSobolevNorm liftSobolevNorm
  positivity
  apply wordSobolevNorm_postcomp_le
  any_goals assumption
  unfold weight
  positivity
end EulerSobolevGevreyOperators

namespace EulerSobolevDriftNorm

open EulerSobolevGevreyOperators EulerSobolevDerivativeNorm

def weightedDriftNorm {s} q N ρ (L : CLM Vector3 (Domain 4))
    (u : SobolevSpace s) :=
  ∑ n ∈ range (N+1), weight ρ n * mappedBlockNorm (L.compLpL 2 $ liftMeasure) q n u

theorem weightedDriftNorm_velocityMap_le {s} q N ρ (hr' : 0 < ρ)
    L (hL : ∀ i, ‖L i‖ ≤ 1) (u : SobolevSpace s) :
    weightedDriftNorm q N ρ (velocityMap L) u ≤ 4 * weightedNorm q N ρ u := by
  unfold weightedDriftNorm weightedNorm mappedBlockNorm blockNorm weight
  simp [levelNorm_eq_words, mul_sum, mul_left_comm]
  gcongr
  apply le_of_opNorm_le
  grw [norm_compLpL_le]
  exact opNorm_le_bound _ zero_le_four fun z ↦ le_trans (norm_le_sum_coordinates 4 _) $ le_of_le_of_eq (sum_le_sum fun i _ ↦ le_of_opNorm_le _ (hL i) z) $ by simp

/-- Exact representative identity for the finite weighted drift norm. -/
theorem weightedDriftNorm_eq_classical {s} q N (hN : N+q ≤ s) ρ
    {L} (u : SobolevSpace s) f
    (hu : value u =ᵐ[liftMeasure] f)
    (hf : LiftSmooth f) :
    weightedDriftNorm q N ρ L u =
      ∑ n ∈ range (N+1), weight ρ n * wordSobolevNorm q n (L ∘ f) := by
  have h n (f : _ → Domain 4) : wordSobolevNorm q n f = ∑ r ∈ range (q+1), wordSobolevNorm 0 (n+r) f := by
    induction n generalizing f
    simp
    unfold wordSobolevNorm liftSobolevNorm
    simp
    simp [wordSobolevNorm_succ, add_right_comm _ 1, *]
    exact sum_comm
  unfold weightedDriftNorm mappedBlockNorm
  simp [↓h, wordSobolevNorm, liftSobolevNorm, iteratedFieldDerivative_postcomp L _ f hf, Lp.norm_def]
  congr! 5
  rw [toJet_word]
  exact eLpNorm_congr_ae $ (coeFn_compLpL ..).trans $ (word_ae u _ _ f hu hf).fun_comp L
  grind

end EulerSobolevDriftNorm

-- Merged_PacketProfileRecursion
namespace EulerPacketProfileRecursion

open EulerPacketPointJets Nat EulerPacketResidual

abbrev VectorField := Domain → Space
abbrev ScalarField := Domain → ℝ

structure Profile where
  high : VectorField
  mean : VectorField
  corrector : VectorField
  highPressure : ScalarField
  meanPressure : ScalarField

instance : Zero Profile := ⟨⟨0,0,0,0,0⟩⟩

structure Operators where
  interval : Set ℝ
  period : ℝ
  inverseFrame : Domain → CLEnd Space
  strain : Domain → CLEnd Space
  normal : VectorField
  meanSolve : VectorField → VectorField × ScalarField
  highSolve : VectorField → VectorField × ScalarField
  curlCorrector : VectorField → VectorField

def angleMean (P : ℝ) (f : VectorField) : VectorField :=
  fun z ↦ P⁻¹ • ∫ θ in 0..P, f (z.1,(z.2.1,θ))

def velocityJet (s : Set ℝ) (a : ℕ → Profile) (z : Domain) (i : ℕ) : VectorJet :=
  if i=0 then 0 else slicedJet s (a i).high z+slicedJet s (a i).mean z+
    slicedJet s (a $ i-1).corrector z

variable (O : Operators) (p) (a : ℕ → Profile)
def knownJets z :=
  history p (velocityJet O.interval a z) $ slicedJet O.interval (a $ p-1).corrector z

def knownForce : VectorField :=
  fun z ↦ -(linearPart (O.strain z) (slicedJet O.interval (a $ p-1).corrector z)+
    slowPressure (O.inverseFrame z) (pressureJet (a $ p-1).highPressure z)+
    nonlinearGrade (p+1) p (O.inverseFrame z) (O.normal z) (knownJets O p a z))

def meanForce :=
  angleMean O.period $ knownForce O p a

def meanResult :=
  O.meanSolve $ meanForce O p a

def highForce : VectorField :=
  fun z ↦ knownForce O p a z-meanForce O p a z-
    fastAdvection (O.normal z) (slicedJet O.interval (meanResult O p a).1 z)
      (slicedJet O.interval (a 1).high z)

def step :=
  let b := meanResult O p a
  let h := O.highSolve $ highForce O p a
  Profile.mk h.1 b.1 (O.curlCorrector h.1) h.2 b.2

variable (primary)
def profiles : ℕ → Profile :=
  Nat.strongRec fun p a ↦ if p=0 then 0 else if p=1 then primary else
    step O p (fun i ↦ if hi : i<p then a i hi else 0)

@[simp] theorem profiles_zero : profiles O primary 0=0 :=
  strongRec_eq _ 0

@[simp] theorem profiles_one : profiles O primary 1=primary :=
  strongRec_eq _ 1

variable {O primary} in
theorem profiles_step p (hp : 2 ≤ p) :
    profiles O primary p=step O p (profiles O primary) := by
  rw [profiles, strongRec_eq]
  simp only [← profiles.eq_1]
  unfold step highForce meanResult meanForce knownForce knownJets history velocityJet
  simp (disch := omega) [dite_eq_left, ite_eq_right]

-- Merged_PacketRecursiveForcing

@[simp] theorem zero_high : Profile.high 0=0 := rfl
@[simp] theorem zero_mean : Profile.mean 0=0 := rfl
@[simp] theorem zero_corrector : Profile.corrector 0=0 := rfl
@[simp] theorem zero_highPressure : Profile.highPressure 0=0 := rfl
@[simp] theorem zero_meanPressure : (0 : Profile).meanPressure=0 := rfl

variable (N) (a : ℕ → Profile)
def assembledJets z :=
  assemble N (fun i ↦ slicedJet O.interval (a i).high z+slicedJet O.interval (a i).mean z)
    fun i ↦ slicedJet O.interval (a i).corrector z

theorem assembledJets_eq_velocityJet (ha : a 0=0)  z : knownJets O (N+1) a z = assembledJets O N a z := by
  funext i
  unfold knownJets history velocityJet assembledJets assemble shiftUp truncate
  split_ifs
  all_goals cases i
  all_goals simp_all [slicedJet_zero']
  all_goals omega

-- Merged_PacketRecursiveCancellation

def assembledVelocity :=
  assemble N (fun i ↦ (a i).high+(a i).mean) fun i ↦ (a i).corrector

def assembledPressure :=
  assemble N (fun i ↦ (a i).meanPressure) fun i ↦ (a i).highPressure

variable (z)
def recursiveGrade p :=
  coefficient (N+1) (linearPart $ O.strain z) (slowPressure $ O.inverseFrame z)
    (fastPressure $ O.normal z) (slowAdvection $ O.inverseFrame z) (fastAdvection $ O.normal z)
    (assembledJets O N a z) (assemble N (fun i ↦ pressureJet (a i).meanPressure z) fun i ↦ pressureJet (a i).highPressure z) p

-- Merged_PacketRecursiveBase

/-! The initial profile and the zero/first grades of the actual recursive packet. -/

def primaryProfile (O : Operators) A π :=
  Profile.mk A 0 (O.curlCorrector A) π 0

-- Merged_PacketRecursiveResidual

/-! The literal residual of the generated finite packet contains only the uncancelled tail. -/

/-!
Exact residual-tail grades. Fast pressure is absent beyond degree N, and
only degree N+1 retains the linear terminal corrector and slow pressure.
-/

/-- The existing known-jet constructor is exactly the complete finite velocity family. -/

theorem recursiveGrade_tail O N n (hn : N+1 ≤ n)
    a (ha : a 0=0) z :
    recursiveGrade O N a z n =
      (if n=N+1 then
        linearPart (O.strain z) (slicedJet O.interval (a N).corrector z)+
        slowPressure (O.inverseFrame z) (pressureJet (a N).highPressure z) else 0) +
      nonlinearGrade (N+1) n (O.inverseFrame z) (O.normal z) (knownJets O (N+1) a z) := by
  unfold recursiveGrade coefficient nonlinearGrade shiftDown truncate
  split_ifs
  all_goals simp_all [assembledJets_eq_velocityJet .., assembledJets, assemble, shiftUp, add_assoc]
  all_goals try omega
  exact sum_eq_zero fun i hi ↦ sum_eq_zero fun j hj ↦ ite_eq_right $ by grind

end EulerPacketProfileRecursion

open Set EulerSobolevTransport EulerVolterraConvolution EulerSobolevHeatGenerator EulerMixedH5Product EulerIntegralPathLimit EulerRepresentativeMetricEvolution EulerLiftedWeakDerivative Real
open scoped NNReal
abbrev iccMap {E F} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] T (A : CLM E F) : IccPath T E →L[ℝ] IccPath T F := A.compLeftContinuous ℝ $ EvolutionInterval T
abbrev IsMild q ν hn T hT u0 (f : SobPath T q) (u : SobPath T $ q+1) :=
  ∀ t : EvolutionInterval T, u t = heatOperator (q+1) (2*ν*t.val).toNNReal u0 + ∫ r in 0..t.val, heatKernel q ν hn r (extendPath hT f $ t.val-r)

-- Merged_DuhamelEquation
section
open intervalIntegral Filter.Eventually Real EulerGaussianCylinderHeat EulerParabolicContinuation

theorem gained_mild_iff {q ν hn T hT u0 f u} :
    IsMild q ν hn T hT u0 f u ↔
    ∀ t, truncateOperator q (u t) =
      heatFlow q ν t (truncateOperator q u0)+duhamel ν T hT f t := forall_congr' fun t ↦ by
  have h : truncateOperator q (∫ r in 0..t, heatKernel q ν hn r (extendPath hT f $ t - r)) = duhamel ν T hT f t := by
    rw [← intervalIntegral_comp_comm _ $
      heat_convolution_integrable ..]
    refine .trans ?_ (by simpa [duhamel, heatFlow] using integral_comp_sub_left (fun s ↦ heatFlow q ν (t - s) $ extendPath hT f s) t (a := 0) (b := t))
    exact integral_congr_ae $ .of_forall fun r hr ↦ value_injective $ by
      simp [heatKernel, (uIoc_of_le t.2.1 ▸ hr).1]
      exact congrArg (cylinderHeat · _) (toNNReal_of_nonneg _).symm
  simp [← h, ← value_injective.eq_iff]
  rfl

theorem viscous_mild_block_hasDerivAt {p q} hp
    (A : SobolevSpace q →L[ℝ] SobolevSpace p)
    (hA : ∀ v u, A (heatOperator q v u) = heatOperator p v (A u))
    ν hn T hT u0
    (source : SobPath T q) (u : SobPath T $ q + 1)
    (hsol : IsMild q ν hn T hT u0 source u)
    t ht :
    HasDerivAt (value $ A $ truncateOperator q $ extendPath hT u ·)
      (ν • laplacianEvaluation p hp (A $ truncateOperator q $ u ⟨t, Ioo_subset_Icc_self ht⟩) +
        value (A $ source ⟨t, Ioo_subset_Icc_self ht⟩)) t := by
  set f := iccMap T A source
  have hsol s : A (truncateOperator q $ u s) = heatFlow p ν s (A $ truncateOperator q u0) + duhamel ν T hT f s := by
    rw [gained_mild_iff.1 hsol s, map_add, duhamel, ← A.intervalIntegral_comp_comm $ (shiftedHeat_continuous ..).intervalIntegrable 0 s]
    simp [heatFlow, hA]
    rfl
  have hs := shiftedHeat_continuous ν T hT f
  have hd r := (valueOperator p).continuous.comp $ hs r
  have h0 a b (h : a ≤ b) u : heatFlow p ν (a - b) u = u := by
    rw [heatFlow, toNNReal_of_nonpos $ by nlinarith]
    simp
  have hg r : heatFlow p ν (max r 0) = heatFlow p ν r := by
    unfold heatFlow
    congr 1
    ext
    simp [max_def]
    split_ifs <;> nlinarith
  have hL r : LipschitzWith (nnabs $ 4 * ν * norm f) fun x ↦ value (heatFlow p ν (x - r) $ extendPath hT f r) := .of_dist_le_mul fun s t ↦ by
    simpa [hg, abs_of_pos hn] using (lipschitzOnWith_univ.1 $ (((convex_Ioi (0:ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun x hx ↦ (heatFlow_value_hasDerivAt hp ν hn (extendPath hT f r) x hx).hasDerivWithinAt) (C := 4 * nnnorm ν * nnnorm f) fun x _ ↦ by
      simp [← NNReal.coe_le_coe, norm_smul, heatFlow]
      grw [laplacianEvaluation_bound, heatOperator_bound, extendPath_norm_le]
      linarith).closure $ by exact ((cylinderHeat_continuous _).comp $ by fun_prop).continuousOn).comp (LipschitzWith.id.max_const 0).lipschitzOnWith fun x _ ↦ by simp).dist_le_mul (s - r) $ t - r
  refine (((heatFlow_value_hasDerivAt hp ν hn ?_ t ht.1).add $ ((hasDerivAt_integral_of_dominated_loc_of_lip univ_mem (of_forall fun r ↦ (hd r).aestronglyMeasurable) ((hd t).intervalIntegrable _ _)
    (((ν • laplacianEvaluation p hp).continuous.comp $ hs t).aestronglyMeasurable.indicator $ measurableSet_Iic (a := t))
    (of_forall fun r _ ↦ (hL r).lipschitzOnWith)
    intervalIntegrable_const $ (Measure.ae_ne volume t).mono fun s hst _ ↦ by
      rcases hst.lt_or_gt with hst | hts
      exact ((heatFlow_value_hasDerivAt hp ν hn _ _ $ by linarith).comp_sub_const t s).congr_deriv $ by simp [le_of_lt hst]
      simpa [hts.not_ge] using (hasDerivAt_const t _).congr_of_eventuallyEq $ by
        filter_upwards [Iio_mem_nhds hts] with r hr
        rw [h0 _ _ hr.le]).2.congr_of_eventuallyEq $ of_forall fun r ↦ symm (intervalIntegral_comp_comm _ $ (hs r).intervalIntegrable 0 T)).add $ (valueOperator p).hasFDerivAt.comp_hasDerivAt t ((extendPath_continuous T hT f).integral_hasStrictDerivAt T t).hasDerivAt).congr_of_eventuallyEq ?_).congr_deriv ?_
  rotate_left
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  rw [extendPath, projIcc_of_mem hT hr, hsol, duhamel, ← integral_add_adjacent_intervals ((hs r).intervalIntegrable 0 T) $ (hs r).intervalIntegrable T r, integral_congr (a := T) (b := r) fun s hs ↦ h0 _ _ (uIcc_of_ge hr.2 ▸ hs).1 _]

  rfl
  rw [hsol, map_add, smul_add, add_assoc, extendPath, projIcc_of_mem hT $ Ioo_subset_Icc_self ht]
  congr 2
  exact (integral_indicator $ Set.Ioo_subset_Icc_self ht).trans $ intervalIntegral_comp_comm _ $ (hs t).intervalIntegrable 0 t

-- Merged_HeatRestart
/-! Exact restart identities for the genuine cylinder heat and Bochner Duhamel integrals. -/

-- Merged_InjectivePathDerivativeWithin

/-! Genuine closed-interval derivatives lift through injective bounded embeddings. -/

variable {F : Type*} [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A continuous stronger-space derivative is genuine even at the interval endpoints. -/
theorem EulerInjectivePathDerivative.hasDerivWithinAt_of_injective_map (L : CLM E F) (hL : Function.Injective L)
    T hT (u f : IccPath T E)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (L $ extendPath hT u ·)
      (L $ extendPath hT f t) t) t :
    HasDerivWithinAt (extendPath hT u) (f t) (EvolutionInterval T) t := by
  refine ((EulerContinuousTimeIntegral.integral_hasDerivWithinAt T hT f t).const_add ?_).congr_of_mem (fun r _ ↦ hL ?_) t.2
  swap
  erw [map_add, ← L.intervalIntegral_comp_comm $ (extendPath_continuous ..).intervalIntegrable _ _]
  exact integral_equation_of_hasDerivAt T hT (iccMap T L u) (iccMap T L f) hd _

end

-- Merged_EulerCorrectionLocal
section

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
namespace EulerQuadraticSource
def source (P : CLEnd Y) r (A : CLM X Y) (B : CLM X $ CLM X Y) u :=
  -P (r + A u + B u u)
structure Coefficients (T : Type*) [TopologicalSpace T] (X Y : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  projection : ContinuousMap T (CLEnd Y)
  forcing : ContinuousMap T Y
  linear : ContinuousMap T (CLM X Y)
  quadratic : ContinuousMap T (CLM X (CLM X Y))

variable (C : Coefficients T X Y)
def Coefficients.apply t u :=
  source (projection C t) (forcing C t) (linear C t) (quadratic C t) u

theorem Coefficients.continuous :
    Continuous fun p : T × X ↦ apply C p.1 p.2 := by
  unfold Coefficients.apply source
  fun_prop

def timeInclusion {T S} (hTS : T ≤ S) : IccPath T (EvolutionInterval S) :=
  ⟨fun t ↦ ⟨t, Icc_subset_Icc_right hTS t.2⟩, by fun_prop⟩

def sourcePath {U} [TopologicalSpace U] (C : Coefficients T X Y) (g : ContinuousMap U T) (u : ContinuousMap U X) :
    ContinuousMap U Y := ⟨fun t ↦ C.apply (g t) $ u t, C.continuous.comp $ g.continuous.prodMk u.continuous⟩

end EulerQuadraticSource

namespace EulerAllOrderCorrectionData

structure CoefficientTower (T : ℝ) where
  coefficient : EvolutionInterval T → SmoothCoefficient
  jet : ∀ q t, CoefficientJet standardDirection q $ coefficient t
  continuous : ∀ q, Continuous fun t ↦ coefficientSobolevOperator $ jet q t

instance {T : ℝ} : CoeFun (CoefficientTower T) (fun _ ↦ EvolutionInterval T → SmoothCoefficient) :=
  ⟨(·.coefficient)⟩

structure FieldTower (T : ℝ) where
  field : IccPath T LiftL2
  realization : ∀ q, SobPath T q
  value_eq : ∀ q t, value (realization q t)=field t

structure Data (T : ℝ) where
  κ : ℝ
  direction : Vector3
  scale_bound : abs κ ≤ 1
  direction_bound : norm direction ≤ 1
  metric : CoefficientTower T
  metric_continuous : Continuous fun t ↦ (metric t).operator
  coercivity : ℝ
  coercivity_pos : 0 < coercivity
  metric_pos : ∀ t x v, coercivity*norm v^2 ≤ ⟪metric t x v,v⟫
  linear : CoefficientTower T
  quadratic : Fin 3 → CoefficientTower T
  (approximation residual : FieldTower T)

def CoefficientTower.operatorPath {T : ℝ} (A : CoefficientTower T) q : IccPath T
    (CLEnd $ SobolevSpace q) :=
  ⟨_, continuous A q⟩

end EulerAllOrderCorrectionData

open EulerAllOrderCorrectionData EulerQuadraticSource
namespace EulerCorrectionOperators
variable {q} (hq : 6 ≤ q) (i : Fin 3)
def coordinateProduct  :=
  (productHqBilinear hq _ $ coordinate_norm_le 3 i).bilinearComp
    (truncateOperator q) $ truncateOperator q

@[simp] theorem coordinateProduct_apply u v :
    coordinateProduct hq i u v = productHq hq _ (coordinate_norm_le 3 i)
      (truncateOperator q u) (truncateOperator q v) := rfl

variable (C : Fin 3 → CLEnd (SobolevSpace q))
def algebraicBilinear :
    SobolevSpace (q+1) →L[ℝ] SobolevSpace (q+1) →L[ℝ] SobolevSpace q :=
  ∑ i, compL ℝ _ _ _ (C i) ∘L coordinateProduct hq i

theorem algebraicBilinear_apply u v :
    algebraicBilinear hq C u v = ∑ i, C i (coordinateProduct hq i u v) := rfl

variable {T : ℝ} (D : Data T) (hq : 6 ≤ q)
def _root_.EulerAllOrderCorrectionData.Data.coefficients :=
  let L := velocityComponents D.κ D.direction
  let hL := velocityComponents_norm _ _ D.scale_bound D.direction_bound
  let C0 := D.linear.operatorPath q
  let C i := (D.quadratic i).operatorPath q
  let B : EvolutionInterval T → _ := fun t ↦ transportBilinear hq L hL + algebraicBilinear hq (C · t)
  Coefficients.mk ⟨_, continuous_iff_continuousAt.2 (projectedSource_continuousAt D.κ D.direction D.coercivity_pos D.metric_pos · (D.metric.continuous q).continuousAt)⟩ (D.residual.realization q)
    ⟨fun t ↦ B t (D.approximation.realization (q+1) t) + apply ℝ _ (D.approximation.realization (q+1) t) ∘L B t + (C0 t).comp (truncateOperator q), by
      unfold B algebraicBilinear
      fun_prop⟩
    ⟨B, by
      unfold B algebraicBilinear
      fun_prop⟩

variable (t : EvolutionInterval T) (e : SobolevSpace $ q+1)
def _root_.EulerAllOrderCorrectionData.Data.rawSource :=
  (D.coefficients hq).forcing t + (D.coefficients hq).linear t e +
    (D.coefficients hq).quadratic t e e

def _root_.EulerAllOrderCorrectionData.Data.pressure :=
  -pressureSobolevOperator (D.metric.jet q t) D.κ D.direction _ D.coercivity_pos
    (D.metric_pos t) (D.rawSource hq t e)

theorem _root_.EulerAllOrderCorrectionData.Data.pressure_mem_gradient :
    value (D.pressure hq t e) ∈ gradientSpace D.κ D.direction := neg_mem $ show value _ ∈ _ by
      rw [pressureSobolevOperator_value]
      apply Subtype.prop

end EulerCorrectionOperators

open EulerCorrectionOperators
namespace EulerInviscidSobolevEvolution
theorem _root_.EulerAllOrderCorrectionData.Data.source_sobolev {q : ℕ} {T : ℝ} (D : Data T) (hq : 6 ≤ q) t e :
    (D.coefficients hq).apply t e = -D.rawSource hq t e -
      coefficientSobolevOperator (D.metric.jet q t) (D.pressure hq t e) :=
  value_injective $ by
    have h (x : SobolevSpace q) : value (-x) = -value x := rfl
    change _ = -value _ - value _
    rw [coefficientSobolevOperator_value]
    erw [Coefficients.apply, source, ← Data.rawSource, h, projectedSourceOperator_value, Data.pressure, h]
    simp; abel
end EulerInviscidSobolevEvolution

attribute [local simp] Data.rawSource Data.coefficients CoefficientTower.operatorPath

namespace EulerCorrectionResidualCancellation
variable {q : ℕ} {T : ℝ} (D : Data T) (hq : 6 ≤ q) (t : EvolutionInterval T)
def nonlinearity u :=
  coefficientSobolevOperator (D.linear.jet q t) (truncateOperator q u) +
    (D.coefficients hq).quadratic t u u

theorem residual_cancellation e pa :
    (D.residual.realization q t-nonlinearity D hq t (D.approximation.realization (q+1) t)-
        coefficientSobolevOperator (D.metric.jet q t) pa) +
      (-D.rawSource hq t e-
        coefficientSobolevOperator (D.metric.jet q t) (D.pressure hq t e)) =
      -nonlinearity D hq t (D.approximation.realization (q+1) t+e)-
        coefficientSobolevOperator (D.metric.jet q t) (pa+D.pressure hq t e) := by
  simp [nonlinearity]
  abel
end EulerCorrectionResidualCancellation

namespace EulerGevreyOrderZero
variable {s} (hs : 6 ≤ s) (L) (hL : UnitFrame L) (C0 : CLEnd (SobolevSpace s)) (C : Fin 3 → CLEnd (SobolevSpace s)) (background : SobolevSpace $ s+1) (r : SobolevSpace s) (e : SobolevSpace $ s+1)

def orderZeroSource :=
  r + transportBilinear hs L hL e background + C0 (truncateOperator s e) +
    algebraicBilinear hs C background e + algebraicBilinear hs C e background + algebraicBilinear hs C e e

theorem correctionData_rawSource_split {T}
    (D : Data T) (hs : 6 ≤ s) t e :
    D.rawSource hs t e =
      transportBilinear hs _
        (velocityComponents_norm _ _ D.scale_bound D.direction_bound) (D.approximation.realization (s+1) t+e) e +
      orderZeroSource hs _
        (velocityComponents_norm _ _ D.scale_bound D.direction_bound)
        (coefficientSobolevOperator $ D.linear.jet s t)
        (fun i ↦ coefficientSobolevOperator $ (D.quadratic i).jet s t)
        (D.approximation.realization (s+1) t) (D.residual.realization s t) e := by
  unfold orderZeroSource
  simp; abel
end EulerGevreyOrderZero

end

def transportL2Bilinear {q} (hq : 3 ≤ q) (L : Frame4) :
    SobolevSpace q →L[ℝ] CLM (SobolevSpace 1) LiftL2 :=
  ∑ i, (scalarProductBilinear hq $ L i).bilinearComp
    (.id ℝ _) ((valueOperator 0).comp $ derivativeOperator 0 i)

theorem transportL2Bilinear_apply {q} (hq : 3 ≤ q) (L : Frame4) u e :
    transportL2Bilinear hq L u e = ∑ i, scalarProduct hq (L i) u (value $ derivativeOperator 0 i e) := rfl

theorem metric_transport_bound {q} (hq : 3 ≤ q) κ m {K : SmoothCoefficient} z e
    (hsym : ∀ x v w, ⟪K x v, w⟫ = ⟪v, K x w⟫)
    (hz : value z ∈ divergenceFreeSpace κ m) (B : ℝ≥0) (hzB : ∀ᵐ x ∂liftMeasure, ‖value z x‖ ≤ B) :
    |⟪K.operator (value e), transportL2Bilinear hq (velocityComponents κ m) z e⟫| ≤
      1 / 2 * K.firstBound * ((abs κ + norm m) * B) * ‖value e‖ ^ 2 := by
  apply binary_le_of_smooth (fun p ↦ |⟪K.operator (valueOperator 1 p.1), transportL2Bilinear hq _ z p.1⟫|) (_ * ‖valueOperator 1 ·.1‖ ^ 2)
  fun_prop
  fun_prop
  intro a _ g _ hrep _ hg _ hfL _
  have hDg :=
    (memLp_finsetSum _ fun w _ ↦ (hfL 1 w).norm).of_le_mul
      (smoothField_continuous _ $ fieldFDeriv_smooth g hg).aestronglyMeasurable
      $ .of_forall fun x ↦ ((PiLp.basisFun 2 ℝ _).map coordinateEquiv.toLinearEquiv).opNorm_le (norm_nonneg _) fun i ↦ by
        simpa [standardDirection, fieldDerivative, fieldFDeriv] using le_trans (single_le_sum (fun w _ ↦
          norm_nonneg $ iteratedFieldDerivative w g x) $ mem_univ ![i]) $ le_norm_self _
  convert metric_transport_inner_bound κ m K.measurable _ _ hrep K.smooth hg hDg hsym hz _ _ _ K.norm_bound K.norm_first hzB using 3
  rfl
  ext1
  filter_upwards [sum_scalarProduct_ae hq (velocityComponents κ m) z .rfl hrep hg, liftedTransport_ae κ m _ _ hDg _ hzB]
  intros
  simp_all [← velocityComponents_direction, fieldDerivative, transportL2Bilinear_apply]
  rfl
  exact e
