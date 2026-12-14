import PDE.Evolution.LpEvolution
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Sobolev point evaluation and smooth products

Pointwise evaluation of cylinder Sobolev fields, smooth orbits, word blocks, Duhamel/heat
continuation identities, and time-path gluing.
-/

open ContinuousLinearMap
open scoped ContDiff Topology
set_option maxHeartbeats 1600000

variable {E T : Type*} [NormedAddCommGroup E] [TopologicalSpace T]
noncomputable section

open Filter Fin MeasureTheory EulerLpCylinderTranslation EulerLiftedGradientSpace EulerMetricTransport EulerCylinderSobolev EulerSpatialSobolevInverse EulerCylinderSobolevSpace EulerParameterWordGevrey EulerCylinderMollifier EulerMollifierRepresentative EulerVectorCylinder EulerGeneralCylinderAlgebra EulerTransportDerivatives Fintype EulerSobolevHeat EulerCylinderCoordinates
open scoped ENNReal

-- Merged_SobolevSmoothProduct
namespace EulerCylinderSmoothOrbit

variable (u : LiftL2)
abbrev SmoothOrbit :=
  ContDiff ℝ ∞ (translate · u)

variable (q : ℕ) (u : LiftL2) (hu : SmoothOrbit u)
def sobolev : SobolevSpace q :=
  ⟨fun w ↦ wordDerivative standardDirection (translate · u) w.2 0,
    ClosedSubmodule.mem_iInf.mpr fun ⟨_, w, i⟩ ↦ by
      change HasDerivAt (fun t ↦ translate (t • standardDirection i) $ wordDerivative standardDirection (translate · u) w 0) _ 0
      simp_rw [orbit_wordDerivative standardDirection translate_add hu]
      refine (((wordDerivative_contDiff standardDirection hu w).differentiable (by simp) 0).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_id 0).smul_const _) $ by simp).congr_deriv ?_
      rw [one_smul]
      exact ((hu.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top _) 0).iteratedFDeriv_succ_apply_left' (m := standardDirection ∘ cons i w)).symm⟩

@[simp] theorem sobolev_value : value (sobolev q u hu) = u := by
  simp [value, sobolev, emptyWord, wordDerivative_zero]

theorem mollify_smoothOrbit n u :
    SmoothOrbit $ mollify n u := by
  simpa [SmoothOrbit, Function.comp_def, orbit, euclideanCover,
    translate, translation] using
    (mollify_orbit_contDiff ..).comp
      coordinateEquiv.symm.contDiff

end EulerCylinderSmoothOrbit
open EulerCylinderSmoothOrbit Classical
namespace EulerCylinderSobolevSpace
def sobolevMollifier q n :=
  liftOperator q (mollifierOperator n)
    $ fun _ _ ↦ (mollify_translation ..).symm

variable {q}
theorem sobolevMollifier_tendsto u :
    Tendsto (sobolevMollifier q · u) atTop $ 𝓝 u :=
  tendsto_subtype_rng.2 $ tendsto_pi_nhds.2 fun _ ↦ mollify_tendsto _

def sobolevEmbeddingConstant q :=
  (3 * cylinderEmbeddingConstant) * (card $ SobolevWord q : ℝ)

theorem sobolevEmbeddingConstant_nonneg q : 0 ≤ sobolevEmbeddingConstant q :=
  by
  unfold sobolevEmbeddingConstant
  positivity [cylinderEmbeddingConstant_nonneg]

theorem sumNorm_eq_classical (u : SobolevSpace q) f
    (hrep : value u =ᵐ[liftMeasure] f)
    (hf : LiftSmooth f) :
    sumNorm u = liftSobolevNorm q f := by
  rw [sumNorm, liftSobolevNorm, sum_sigma, ← sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun w _ ↦
    (Lp.norm_def _).trans $ congrArg ENNReal.toReal $ eLpNorm_congr_ae $ word_ae u n.is_le w f hrep hf

theorem norm_le_of_smooth_rep (u : SobolevSpace 3) f
    (hrep : value u =ᵐ[liftMeasure] f)
    (hf : LiftSmooth f) x :
    ‖f x‖ ≤ sobolevEmbeddingConstant 3 * norm u := by
  have := cylinderEmbeddingConstant_nonneg
  grw [vector_cylinder_pointwise_le_H3 3 f hf
    (fun j hj w ↦ (Lp.memLp _).ae_eq $ word_ae u hj w f hrep hf) x,
    ← sumNorm_eq_classical u f hrep hf, sumNorm_le_card_norm]
  simp [sobolevEmbeddingConstant, mul_assoc]

end EulerCylinderSobolevSpace

namespace EulerSobolevPointEvaluation
open Metric Finset
variable (u : SobolevSpace 3)

theorem uniform_word {m} (w : Fin m → Fin 4) (u : SobolevSpace $ m+3) :
    UniformCauchySeqOn (fun n ↦ iteratedFieldDerivative w
      $ smoothMollifier n $ value u) atTop .univ := by
  intro s hs
  rcases mem_uniformity_dist.mp hs with ⟨ε, heps, hdist⟩
  rw [prod_atTop_atTop_eq]
  let v n := sobolevMollifier (m+3) n u
  let W := wordAtLevel 3 m w le_rfl
  have hC := (cauchySeq_iff_tendsto_dist_atTop_0.1
    ((W.continuous.tendsto _).comp $ sobolevMollifier_tendsto u).cauchySeq)
    |>.const_mul (sobolevEmbeddingConstant 3)
  filter_upwards [hC.eventually_lt_const $ by simpa] with ⟨i,j⟩ hij x _
  apply hdist
  rw [dist_eq_norm]
  let f n := smoothMollifier n $ value u
  have hf n := smoothMollifier_smooth n $ value u
  have hv n : value (W $ v n) =ᵐ[liftMeasure] iteratedFieldDerivative w (f n) := by
    rw [wordAtLevel_value]
    exact word_ae (v n) (by omega) w (f n) (mollify_ae_smoothMollifier ..) $ hf n
  exact (norm_le_of_smooth_rep (W (v i) - W (v j)) _
    ((Lp.coeFn_sub ..).trans $ (hv i).sub $ hv j)
    (fun y ↦ (iteratedFieldDerivative_smooth w _ (hf i) y).sub
      $ iteratedFieldDerivative_smooth w _ (hf j) y) x).trans_lt (by
    simpa only [dist_eq_norm, Function.comp_apply] using hij)

theorem uniform_mollifier :
    ∃ g, (TendstoUniformly (smoothMollifier · (value u)) g atTop ∧ Continuous g) ∧
      value u =ᵐ[liftMeasure] g := by
  have := uniform_word elim0 u
  have hg := tendstoUniformlyOn_univ.1 $ this.tendstoUniformlyOn_of_tendsto
    fun x _ ↦ (this.cauchySeq trivial).tendsto_limUnder
  obtain ⟨i, hi, hs⟩ := ((tendstoInMeasure_of_tendsto_Lp $ mollify_tendsto $ value u).congr_left fun n ↦ mollify_ae_smoothMollifier ..).exists_seq_tendsto_ae'
  exact ⟨_, ⟨hg, hg.continuous $ .of_forall fun n ↦ smoothField_continuous _ $ smoothMollifier_smooth n _⟩,
    hs.mono fun x hx ↦ tendsto_nhds_unique hx $ (hg.tendsto_at x).comp hi⟩

def representative :=
  choose $ uniform_mollifier u

theorem representative_continuous : Continuous $ representative u :=
  (choose_spec $ uniform_mollifier u).1.2

theorem representative_ae :
    value u =ᵐ[liftMeasure] representative u :=
  (choose_spec $ uniform_mollifier u).2

theorem representative_bound x :
    ‖representative u x‖ ≤ sobolevEmbeddingConstant 3*norm u :=
  le_of_tendsto_of_tendsto' ((choose_spec $ uniform_mollifier u).1.1.tendsto_at x).norm
    ((sobolevMollifier_tendsto u).norm.const_mul _) fun n ↦
    norm_le_of_smooth_rep (sobolevMollifier 3 n u) _
      (mollify_ae_smoothMollifier ..) (smoothMollifier_smooth n _) x

theorem _root_.EulerCylinderSobolevSpace.value_ae_bound {q} (hq : 3 ≤ q) (v : SobolevSpace q) :
    ∀ᵐ x ∂liftMeasure, ‖value v x‖ ≤ sobolevEmbeddingConstant q * norm v := by
  filter_upwards [representative_ae $ restrictOperator hq v] with x hx
  have := cylinderEmbeddingConstant_nonneg
  have := sobolevEmbeddingConstant_nonneg 3
  grw [show value v x = _ from hx, representative_bound, restrictOperator_bound]
  unfold sobolevEmbeddingConstant
  gcongr
  exact card_le_of_injective _ $ (castLE_injective $ by omega).sigma_map fun _ ↦ Function.injective_id

open scoped BoundedContinuousFunction

/-- The H³ embedding, with the uniform norm on the representative. -/
def boundedRepresentative : CLM (SobolevSpace 3) (BoundedContinuousFunction LiftDomain Vector3) :=
  let C := sobolevEmbeddingConstant 3
  let f (u : SobolevSpace 3) := BoundedContinuousFunction.ofNormedAddCommGroup
    (representative u) (representative_continuous u) (C * norm u) $ representative_bound u
  LinearMap.mkContinuous
    ⟨⟨f, fun u v ↦ BoundedContinuousFunction.ext $ congrFun $
      Measure.eq_of_ae_eq ((representative_ae ..).symm.trans $ (Lp.coeFn_add ..).trans $
        (representative_ae u).add (representative_ae v))
        (representative_continuous _) ((representative_continuous u).add $ representative_continuous v)⟩,
      fun c u ↦ BoundedContinuousFunction.ext $ congrFun $
        Measure.eq_of_ae_eq ((representative_ae ..).symm.trans $ (Lp.coeFn_smul ..).trans $
          (representative_ae u).const_smul c)
          (representative_continuous _) ((representative_continuous u).const_smul c)⟩
    C fun u ↦ BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
      (mul_nonneg (sobolevEmbeddingConstant_nonneg 3) $ norm_nonneg u) $ representative_bound u

variable (x)
open ENat EulerSobolevDerivativeNorm in
/-- Compatible closed arrays at every order give one smooth representative. -/
theorem exists_smooth_representative v
    (J : ∀ q, SobolevSpace q) (hJ : ∀ q, value (J q) = v) :
    ∃ g, (∀ x, ContDiff ℝ ∞ $ localFieldLift g x) ∧ v =ᵐ[liftMeasure] g := by
  rcases hJ 3 ▸ uniform_mollifier _ with ⟨g, hg, hae⟩
  refine ⟨g, fun x ↦ coordinateEquiv.contDiff_comp_iff.1 ?_, hae⟩
  have hC m : UniformCauchySeqOn
      (fun k ↦ iteratedFDeriv ℝ m $ euclideanLift (smoothMollifier k v) x) atTop .univ := by
    intro s hs
    rcases mem_uniformity_dist.mp hs with ⟨ε,he,h⟩
    filter_upwards [eventually_all.2 fun w ↦ uniform_word w (J $ m+3) _ $ dist_mem_uniformity $ div_pos he $ pow_pos four_pos m] with p hp z _
    apply h
    grw [dist_eq_norm, multilinear_norm_le_coordinate_sum]
    simp [← euclideanLift_iteratedFieldDerivative, smoothMollifier_smooth, ← dist_eq_norm]
    refine lt_of_lt_of_eq (sum_lt_sum_of_nonempty univ_nonempty fun w _ ↦ hJ _ ▸ hp w _ trivial) ?_
    simp
    field_simp
  choose F hF using fun z m ↦ cauchySeq_tendsto_of_complete $ (hC m).cauchySeq $ Set.mem_univ z
  exact ((hasFTaylorSeriesUpTo_top_iff' le_rfl).2
    ⟨fun z ↦ tendsto_nhds_unique (((continuous_eval_const _).tendsto _).comp $ hF z 0)
      $ hg.1.tendsto_at _, fun m ↦ hasFDerivAt_of_tendstoUniformly
        ((continuousMultilinearCurryLeftEquiv ℝ _ _).isometry.uniformContinuous.comp_tendstoUniformly $ tendstoUniformlyOn_univ.1 $ (hC _).tendstoUniformlyOn_of_tendsto fun z _ ↦ hF z _)
        (fun k y ↦ ((euclideanLift_smooth _ (smoothMollifier_smooth k v) x).differentiable_iteratedFDeriv
          (mod_cast natCast_lt_top m) y).hasFDerivAt) (hF · m)⟩).contDiff

end EulerSobolevPointEvaluation
theorem EulerCylinderSmoothOrbit.exists_smooth_representative v
    (hv : SmoothOrbit v) :
    ∃ g, (LiftSmooth g) ∧ v =ᵐ[liftMeasure] g :=
  EulerSobolevPointEvaluation.exists_smooth_representative v (sobolev · v hv)
    (sobolev_value · v hv)

open EulerSobolevPointEvaluation

abbrev Frame4 := Fin 4 → CLM Vector3 ℝ
namespace EulerSobolevL2Product
def sobolevProductConstant q :=
  (3 * algebraConstant q) * (card $ SobolevWord q : ℝ)^2

theorem sobolevProductConstant_nonneg q : 0 ≤ sobolevProductConstant q :=
  by
  unfold sobolevProductConstant
  positivity [algebraConstant_nonneg q]

end EulerSobolevL2Product
/-- Every continuous inequality proved for actual smooth H∞ representatives passes to the genuine finite Sobolev space. -/
theorem EulerSmoothInequalityTransfer.binary_le_of_smooth {q}
    (F G : SobolevSpace q × SobolevSpace q → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hbound : ∀ u v f g,
      value u =ᵐ[liftMeasure] f →
      value v =ᵐ[liftMeasure] g →
      (LiftSmooth f) →
      (LiftSmooth g) →
      (∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative w f) 2 $ liftMeasure) →
      (∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative w g) 2 $ liftMeasure) →
      F (u,v) ≤ G (u,v)) u v : F (u,v) ≤ G (u,v) := by
  apply (isClosed_le hF hG).mem_of_tendsto $ (sobolevMollifier_tendsto u).prodMk_nhds $ sobolevMollifier_tendsto v
  filter_upwards with n
  apply hbound
  all_goals first | apply mollify_ae_smoothMollifier | apply smoothMollifier_smooth | exact fun j w ↦ (Lp.memLp _).ae_eq $ word_ae (sobolev j _ $ mollify_smoothOrbit ..) le_rfl w _ (by rw [sobolev_value]; exact mollify_ae_smoothMollifier ..) $ smoothMollifier_smooth n _

-- Merged_SobolevWordBlocks
theorem wordAtLevel_ae {s} q n w (h : n+q ≤ s)
    u f
    (hu : value u =ᵐ[liftMeasure] f) (hf : LiftSmooth f) :
    value (wordAtLevel q n w h u) =ᵐ[liftMeasure]
      iteratedFieldDerivative w f :=
  by simpa using word_ae u (by omega) w f hu hf

theorem continuous_sumNorm q : Continuous $ sumNorm (q := q) :=
  continuous_finsetSum _ fun w _ ↦ (wordOperator w).continuous.norm

open Finset EulerSobolev EulerJetProductBounds EulerPacketWeights EulerH6Pressure EulerH6Nonlinear EulerWeightedConvolution EulerRealCylinder EulerPressureJetIdentities EulerSmoothInequalityTransfer RealInnerProductSpace

namespace EulerH6Nonlinear
theorem transportField_smooth {b} (g : LiftDomain → Vector3)
    (hb : LiftSmooth b)
    (hg : LiftSmooth g) :
    LiftSmooth (transportField 3 b g) := fun x ↦ by
  unfold localFieldLift transportField
  simpa [localFieldLift, coordinate] using ContDiff.sum fun i _ ↦ (postcomp_smooth (coordinate 4 i) b hb x).smul $ fieldDerivative_smooth _ g hg x

end EulerH6Nonlinear

/-- A Sobolev block measured after applying a bounded operator to every word. -/
def mappedBlockNorm {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s} (L : CLM LiftL2 E) q n (u : SobolevSpace s) :=
  ∑ r ∈ range (q+1), ∑ w : Fin (n+r) → Fin 4, ‖L ((toJet u).word w)‖

namespace EulerSobolevGevreyOperators
variable {s : ℕ}
def weightedNorm q N ρ (u : SobolevSpace s) :=
  ∑ n ∈ range (N+1), weight ρ n * blockNorm (toJet u) q n

def weightedCoefficient {A}
    (K : CoefficientJet standardDirection s A) q N ρ :=
  ∑ n ∈ range (N+1), weight ρ n * coefficientBlock K q n

theorem weightedNorm_nonneg q N ρ (hr' : 0 < ρ) (u : SobolevSpace s) :
    0 ≤ weightedNorm q N ρ u := by
  unfold weightedNorm weight blockNorm
  simp [levelNorm_eq_words]
  positivity

theorem weightedCoefficient_nonneg {A}
    (K : CoefficientJet standardDirection s A) q N ρ (hr' : 0 < ρ) :
    0 ≤ weightedCoefficient K q N ρ :=
  sum_nonneg fun n _ ↦ mul_nonneg (weight_pos hr' n).le $ coefficientBlock_nonneg _

end EulerSobolevGevreyOperators

open Set EulerVolterraConvolution EulerSobolevHeatGenerator EulerMixedH5Product Real
open scoped NNReal
abbrev SobPath T q := IccPath T $ SobolevSpace q
abbrev UnitFrame (L : Frame4) := ∀ i, ‖L i‖ ≤ 1
theorem EulerParabolicContinuation.heat_convolution_integrable q ν (hnu : 0 < ν) T (hT : 0 ≤ T)
    (f : SobPath T q) (t : EvolutionInterval T) :
    IntervalIntegrable (fun r ↦ heatKernel q ν hnu r $ extendPath hT f $ t-r) volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le t.2.1).2 $
    ((integrableOn_indicator_iff measurableSet_Iic).1 $ causalIntegrand_integrable T hT _ _ (heatKernel_joint_continuous q ν hnu)
      (parabolicKernelBound_integrable ν T hT) (parabolicKernelBound_nonneg ν · ·.1)
      (heatKernel_bound q ν hnu · ·.1) f t).mono_set $ subset_inter Ioc_subset_Iic_self $ Ioc_subset_Ioc_right t.2.2

-- Merged_DuhamelEquation
section
open intervalIntegral Filter.Eventually Real EulerGaussianCylinderHeat EulerParabolicContinuation

theorem shiftedHeat_continuous {q} ν T (hT : 0 ≤ T) (f : SobPath T q) t :
    Continuous fun s ↦ heatFlow q ν (t - s) $ extendPath hT f s := by
  have := heatOperator_joint_continuous q
  unfold heatFlow extendPath
  fun_prop

def duhamel {q} ν T (hT : 0 ≤ T) (f : SobPath T q) t :=
  ∫ s in 0..t, heatFlow q ν (t - s) (extendPath hT f s)

end

-- Merged_SobolevLaplacian

namespace EulerBaseTransportL2
def baseTransportConstant := 4*63*5460*1365*mixedConstant
theorem baseTransportConstant_nonneg : 0 ≤ baseTransportConstant := by simp [baseTransportConstant, mixedConstant_nonneg]
end EulerBaseTransportL2

-- Merged_TimePathGluing
namespace EulerTimePathGluing
variable (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : IccPath a E) (v : IccPath b E)
variable {a b} in
def glueFunction t :=
  if t ≤ a then extendPath ha u t else extendPath hb v $ t-a

variable (hmatch : u ⟨a,ha,le_rfl⟩ = v ⟨0,le_rfl,hb⟩)
include hmatch
def gluePath : IccPath (a+b) E :=
  ⟨fun t ↦ glueFunction ha hb u v t, (Continuous.if_le (extendPath_continuous a ha u)
        ((extendPath_continuous b hb v).comp $ continuous_sub_right a) continuous_id continuous_const $ by simp_all [extendPath]).comp continuous_subtype_val⟩
end EulerTimePathGluing

open EulerFiniteMetricEnergy
variable {α β H : Type*} [Fintype α] [Fintype β] [NormedAddCommGroup H]
def weightedMetricSum [InnerProductSpace ℝ H] ρ (order : α → ℕ) (K : CLEnd H) (e : α → β → H) :=
  ∑ i, weight ρ (order i) * familyMetricNorm K (e i)

def weightedForcingSum ρ (order : α → ℕ) (f : α → β → H) :=
  ∑ i, weight ρ (order i) * familyNorm (f i)
