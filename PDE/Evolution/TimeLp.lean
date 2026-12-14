import PDE.Evolution.Volterra

/-!
# Bochner time-Lp spaces and weak time derivatives

Time-Lp spaces of Banach-valued paths, variational (Dirichlet) operators, weak time derivatives
and H¹-in-time products, mean-zero angular primitives, and Gram-inverse paths of bounded
operators.
-/

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
noncomputable section
open scoped ContDiff RealInnerProductSpace Topology ENNReal
open EulerCoerciveProjection EulerCylinderSobolevSpace EulerGaussianCylinderHeat EulerInverseRegularity EulerLiftedGradientSpace MeasureTheory Metric Real Set ContinuousLinearMap Filter Function intervalIntegral L2 LipschitzWith EulerLpConvergence

open EulerVolterraConvolution

-- Merged_TimeLpMap
namespace EulerTimeLp
open BoundedContinuousFunction Lp
section
def timeMeasure (T : ℝ) : Measure ℝ := volume.restrict $ EvolutionInterval T

instance timeMeasureFinite T : IsFiniteMeasure $ timeMeasure T := by
  unfold timeMeasure
  infer_instance

abbrev TimeLp T (E : Type*) [NormedAddCommGroup E] := Lp E 2 $ timeMeasure T

def boundedExtension {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (T : ℝ) (hT : 0 ≤ T) :=
  (compContinuousCLM G ℝ ⟨projIcc 0 T hT, continuous_projIcc⟩).comp
    (ContinuousMap.linearIsometryBoundedOfCompact _ G ℝ).toContinuousLinearEquiv.toContinuousLinearMap

variable (T) (hT : 0 ≤ T) (f : IccPath T E)
theorem ae_Ioo : ∀ᵐ t ∂timeMeasure T, t ∈ Ioo 0 T := ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Icc $ ae_restrict_mem measurableSet_Ioo

def extendBounded :=
  (mkOfCompact f).compContinuous ⟨projIcc 0 T hT, continuous_projIcc⟩

variable {T} in
def pathLp : TimeLp T E :=
  toLpHom 2 (timeMeasure T) $ extendBounded T hT f

theorem pathLp_ae :
    pathLp hT f =ᵐ[timeMeasure T] extendPath hT f :=
  (extendBounded ..).toContinuousMap.coeFn_toAEEqFun _

theorem pathLp_add g :
    pathLp hT (f+g) = pathLp hT f+pathLp hT g := rfl

theorem pathLp_norm_sq :
    ‖pathLp hT f‖^2 = ∫ t in 0..T, ‖extendPath hT f t‖^2 := by
  rw [norm_sq_eq_integral_of_ae $ pathLp_ae .., integral_of_le hT, ← integral_Icc_eq_integral_Ioc, timeMeasure]

end
section
variable [NormedSpace ℝ E] (T) (hT : 0 ≤ T) (A : CLM E F) {r : ℝ} (f : IccPath T E)
theorem pathLp_map :
    A.compLpL 2 (timeMeasure T) (pathLp hT f) =
      pathLp hT (A.compLeftContinuous ℝ (EvolutionInterval T) f) := by measurability

variable {T} in
def pathLpOperator : IccPath T E →L[ℝ] TimeLp T E :=
  (toLp 2 _ ℝ).comp $ boundedExtension T hT

theorem pathLp_smul :
    pathLp hT (r • f) = r • pathLp hT f := rfl

theorem pathLpOperator_apply :
    pathLpOperator hT f = pathLp hT f := rfl

def timeMultiplierMap : IccPath T (CLM E F) →L[ℝ] TimeLp T E →L[ℝ] TimeLp T F :=
  ((ContinuousLinearMap.id ℝ $ CLM E F).holderL _ ∞ 2 2).comp
    $ (toLp ∞ (timeMeasure T) ℝ).comp $ boundedExtension T hT

variable (A : IccPath T (CLM E F))
variable {T} in
def timeMultiplier :=
  timeMultiplierMap T hT A

theorem timeMultiplier_ae  u :
    timeMultiplier hT A u =ᵐ[timeMeasure T] fun t ↦ extendPath hT A t $ u t :=
  EulerLpOperatorField.full_ae ..

theorem timeMultiplier_apply_le u :
    ‖timeMultiplier hT A u‖ ≤ norm A*norm u :=
  norm_le_mul_norm_of_ae_le_mul $ (timeMultiplier_ae ..).mono fun t ht ↦ ht ▸ le_of_opNorm_le _ (extendPath_norm_le T hT A t) _

def timePathApply
    (u : IccPath T E) :=
  ContinuousMap.mk (fun t ↦ A t $ u t) $ by fun_prop

theorem pathLp_timePathApply
    u :
    pathLp hT (timePathApply T A u) = timeMultiplier hT A (pathLp hT u) :=
  ext $ by
    filter_upwards [timeMultiplier_ae T hT A _, pathLp_ae T hT u, pathLp_ae T hT $ timePathApply T A u] with t h1 h2 h3
    rw [h1, h2, h3]
    rfl

end
end EulerTimeLp

-- Merged_TransverseVariationalOperator
open EulerTimeLp
namespace EulerTransverseVariationalInverse

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] (J : CLM V W) (H : CLEnd W)
def dirichletOperator :=
  ContinuousLinearMap.id ℝ V - J.adjoint.comp (H.comp J)

omit [CompleteSpace W] in

theorem timeMultiplier_quadratic_upper T (hT : 0 ≤ T)
    (H : IccPath T $ CLEnd W)  K
    (hH : ∀ t w, ⟪H t w, w⟫ ≤ K * norm w ^ 2)  u :
    ⟪timeMultiplier hT H u, u⟫ ≤ K * norm u ^ 2 :=
  inner_le_mul_norm_sq_of_ae $ (timeMultiplier_ae ..).mono fun _ ht ↦ ht ▸ hH _ _

end EulerTransverseVariationalInverse

-- Merged_TransverseFrameCoordinates

-- Merged_TimeWeakBoundary
section
open Finset ContinuousMap Lp
variable {F : Type*}
section
section
variable [NormedSpace ℝ E]
namespace EulerTerminalTimePrimitive
section
variable (T) (hT : 0 ≤ T) (u : TimeLp T E)
def zeroExtension :=
  (EvolutionInterval T).indicator u

section
omit [NormedSpace ℝ E]
theorem zeroExtension_integrable :
    Integrable $ zeroExtension T u := IntegrableOn.integrable_indicator ((Lp.memLp u).integrable one_le_two) measurableSet_Icc

theorem zeroExtension_ae :
    zeroExtension T u =ᵐ[timeMeasure T] fun t ↦ u t :=
  indicator_ae_eq_restrict measurableSet_Icc
end

def realPrimitive t :=
  ∫ s in T..t, zeroExtension T u s

theorem realPrimitive_continuous :
    Continuous $ realPrimitive T u :=
  (zeroExtension_integrable T u).continuous_primitive T

@[simp] theorem realPrimitive_terminal :
    realPrimitive T u T = 0 := integral_same

/-- The constructed representative is absolutely continuous, also for vector-valued inputs. -/
theorem realPrimitive_absolutelyContinuous :
    AbsolutelyContinuousOnInterval (realPrimitive T u) 0 T :=
  have hi := zeroExtension_integrable T u
  squeeze_zero (fun _ ↦ by positivity)
    (fun _ ↦ sum_le_sum fun _ _ ↦ by
      simp [_root_.dist_eq_norm, realPrimitive, integral_interval_sub_left, hi.intervalIntegrable, hi.norm.intervalIntegrable]
      exact norm_integral_le_abs_integral_norm) $ hi.norm.intervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral right_mem_uIcc

variable {T}

theorem realPrimitive_hasDerivAt_ae [CompleteSpace E]  T (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (realPrimitive T u) (u t) t := by
  filter_upwards [ae_restrict_of_ae $ LocallyIntegrable.ae_hasDerivAt_integral (zeroExtension_integrable T u).locallyIntegrable, zeroExtension_ae T u] with t ht he
  aesop

def primitivePath : IccPath T E :=
  ⟨(realPrimitive T u ·), (realPrimitive_continuous T u).comp continuous_subtype_val⟩

theorem integral_norm_sq_le {a b} (hab : a ≤ b) : ‖intervalIntegral (zeroExtension T u) b a volume‖^2 ≤ (b - a) * norm u^2 := by
  rw [integral_symm, _root_.norm_neg, zeroExtension]
  have hm := (memLp_indicator_iff_restrict measurableSet_Icc).2 $ Lp.memLp u
  have H := integral_mul_norm_le_Lp_mul_Lq (μ := volume.restrict $ Ioc a b) .two_two (memLp_const (1:ℝ)) $ by simpa using hm.norm.restrict _
  simp only [← sqrt_eq_rpow] at H
  simp [hab] at H
  grw [intervalIntegral.norm_integral_le_integral_norm hab, integral_of_le hab, H, mul_pow, sq_sqrt $ by linarith, sq_sqrt $ by positivity]
  gcongr
  exact le_of_le_of_eq (setIntegral_le_integral (hm.integrable_norm_pow two_ne_zero) $ .of_forall fun _ ↦ sq_nonneg _) ((norm_sq_eq_integral_of_ae (zeroExtension_ae T u).symm).trans $ setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [zeroExtension, hx]).symm
include hT in
/-- The continuous-path norm is bounded by the sharp terminal trace constant. -/
theorem primitivePath_norm_le :
    ‖primitivePath u‖ ≤ sqrt T*norm u :=
  (norm_le _ $ by positivity).2 fun t ↦ by
    rw [← sqrt_sq $ norm_nonneg u, ← sqrt_mul hT]
    refine le_sqrt_of_sq_le $ le_trans (integral_norm_sq_le u t.2.2) ?_
    gcongr
    exact sub_le_self T t.2.1

variable (T)
variable {T} in
def terminalPrimitive : CLM (TimeLp T E) (IccPath T E) :=
  ({ toFun := primitivePath
     map_add' u v := ext fun _ ↦ (integral_congr_ae_restrict $ ae_restrict_of_ae $ ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).1 $ coeFn_add u v).trans (indicator_add' ..).eventuallyEq).trans $ integral_add (zeroExtension_integrable ..).intervalIntegrable (zeroExtension_integrable ..).intervalIntegrable
     map_smul' a u := ext fun _ ↦ (integral_congr_ae_restrict $ ae_restrict_of_ae $ ((ae_eq_restrict_iff_indicator_ae_eq measurableSet_Icc).1 $ coeFn_smul a u).trans (indicator_smul ..).eventuallyEq).trans $ integral_smul .. } :
      LinMap (TimeLp T E) $ IccPath T E).mkContinuous _ $ primitivePath_norm_le hT

@[simp] theorem terminalPrimitive_apply
    t : terminalPrimitive hT u t = realPrimitive T u t := rfl

def evaluation (t : EvolutionInterval T) : CLM (TimeLp T E) E :=
  evalCLM ℝ t ∘L terminalPrimitive hT

variable {T} in
def initialTrace : CLM (TimeLp T E) E :=
  evaluation T hT ⟨0, le_rfl, hT⟩

theorem initialTrace_eq_neg_integral :
    initialTrace hT u = -integral (timeMeasure T) u := 
  (integral_symm ..).trans $ by
    rw [integral_of_le hT, ← integral_Icc_eq_integral_Ioc, ← integral_congr_ae $ zeroExtension_ae T u]
    rfl

variable {T} in
def primitiveTimeLp : CLEnd (TimeLp T E) :=
  pathLpOperator hT ∘L terminalPrimitive hT

theorem primitiveTimeLp_ae :
    primitiveTimeLp hT u =ᵐ[timeMeasure T] realPrimitive T u :=
  trans (pathLp_ae ..) $ ae_restrict_of_forall_mem measurableSet_Icc fun _ ht ↦ by simp [extendPath, projIcc_of_mem hT ht]

/-- The initial trace is a bounded map with the exact source trace constant. -/
theorem initialTrace_norm_le :
    ‖initialTrace (E := E) hT‖ ≤ sqrt T :=
  opNorm_le_bound _ (by positivity) fun u ↦ (norm_coe_le_norm _ _).trans $ primitivePath_norm_le hT u

/-- The integral version of the terminal Poincaré estimate, for actual L² derivative data. -/

theorem pathLp_sq_le_half {P : IccPath T E} {g} (hg : Continuous g)
    (h : ∀ t, ‖P t‖^2 ≤ g t.1) :
    ‖pathLpOperator hT P‖^2 ≤ ∫ t in 0..T, g t :=
  le_of_eq_of_le (pathLp_norm_sq ..) $ integral_mono_on hT (((extendPath_continuous ..).norm.pow 2).intervalIntegrable 0 T) (hg.intervalIntegrable 0 T) fun t ht ↦ by simpa [extendPath, projIcc_of_mem hT ht] using h ⟨t, ht⟩

theorem primitiveTimeLp_norm_sq_le :
    ‖primitiveTimeLp hT u‖^2 ≤ T^2/2*norm u^2 :=
  le_of_le_of_eq (pathLp_sq_le_half T hT ((continuous_sub_left _).mul_const _)
    (integral_norm_sq_le u ·.2.2)) $ by simp [integral_comp_sub_left (·)]

/-- The corresponding operator norm bound, suitable for composing variational forms. -/
theorem primitiveTimeLp_norm_le :
    ‖primitiveTimeLp (E := E) hT‖ ≤ sqrt (T^2/2) :=
  opNorm_le_bound _ (by positivity) fun u ↦ by
    simpa [sqrt_mul'] using sqrt_le_sqrt $ primitiveTimeLp_norm_sq_le ..
end

variable [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T)
include hT
theorem terminalPrimitive_injective :
    Injective $ terminalPrimitive (E := E) hT := fun u v huv ↦ ext $ by
  filter_upwards [realPrimitive_hasDerivAt_ae T u, realPrimitive_hasDerivAt_ae T v, ae_Ioo T]
    with t hu hv ht
  exact hu.unique $ hv.congr_of_eventuallyEq $ eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ congrArg (· ⟨s, Ioo_subset_Icc_self hs⟩) huv

theorem eq_realPrimitive_of_ac_hasDerivAt_ae  u (η : ℝ → E)
    (hy : AbsolutelyContinuousOnInterval η 0 T)
    (hder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (u t) t)
    (hterminal : η T = 0)  t (ht : t ∈ EvolutionInterval T) :
    η t = realPrimitive T u t := by
  rcases (hy.sub $ realPrimitive_absolutelyContinuous T u).const_of_ae_hasDerivAt_zero (uIcc_of_le hT ▸ (ae_restrict_iff' measurableSet_Icc).1 (hder.mp $ (realPrimitive_hasDerivAt_ae T u).mono fun s h2 h1 ↦ by simpa using h1.sub h2)) with ⟨c, hc⟩
  simpa [hterminal, sub_eq_zero] using (hc t $ Icc_subset_uIcc ht).trans (hc T right_mem_uIcc).symm
end EulerTerminalTimePrimitive
open EulerTerminalTimePrimitive LinearMap
namespace EulerIntegralPathLimit

/-! Passing genuine Banach-valued evolution equations through uniform time-path limits. -/

variable [CompleteSpace E] (T) (hT : 0 ≤ T) (u f : IccPath T E)

/-- Integration of the actual clamped time path is a bounded linear operator. -/
def pathIntegralOperator (a b : ℝ) : CLM (IccPath T E) E :=
  mkContinuous
    { toFun f := ∫ t in a..b, extendPath hT f t
      map_add' _ _ := integral_add ((extendPath_continuous ..).intervalIntegrable ..) $ (extendPath_continuous ..).intervalIntegrable ..
      map_smul' _ _ := integral_smul .. }
    |b-a| fun _ ↦ le_of_le_of_eq (norm_integral_le_of_norm_le_const fun _ _ ↦ extendPath_norm_le ..) $ mul_comm ..

/-- Interior time derivatives with continuous endpoint traces give the exact integral evolution formula. -/
theorem integral_equation_of_hasDerivAt
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (extendPath hT u) (extendPath hT f t) t)
     t :
    u t = u ⟨0,le_rfl,hT⟩ + pathIntegralOperator T hT 0 t f := by
  simpa [extendPath, pathIntegralOperator, sub_eq_iff_eq_add'] using symm (integral_eq_sub_of_hasDerivAt_of_le t.2.1 (extendPath_continuous ..).continuousOn (fun r hr ↦ hd r ⟨hr.1, lt_of_lt_of_le hr.2 t.2.2⟩) $ (extendPath_continuous ..).intervalIntegrable 0 t)

/-- A continuous path satisfying the actual integral equation has the prescribed interior derivative. -/
theorem hasDerivAt_of_integral_equation
    (heq : ∀ t, u t = u ⟨0,le_rfl,hT⟩ + pathIntegralOperator T hT 0 t f)
     t (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath hT u) (extendPath hT f t) t :=
  (((extendPath_continuous ..).integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _).congr_of_eventuallyEq $ eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hr ↦ (congrArg u $ projIcc_of_mem hT $ Ioo_subset_Icc_self hr).trans $ heq _

end EulerIntegralPathLimit
namespace EulerInitialTimePrimitive
variable (T) (hT : 0 ≤ T) (u : TimeLp T E)
def initialRealPrimitive t :=
  realPrimitive T u t - realPrimitive T u 0

theorem initialRealPrimitive_eq_integral  t :
    initialRealPrimitive T u t = ∫ s in 0..t, zeroExtension T u s :=
  have hi := zeroExtension_integrable T u
  integral_interval_sub_left hi.intervalIntegrable hi.intervalIntegrable

@[simp] theorem initialRealPrimitive_initial :
    initialRealPrimitive T u 0 = 0 := sub_self _

theorem initialRealPrimitive_continuous :
    Continuous $ initialRealPrimitive T u :=
  (realPrimitive_continuous T u).sub continuous_const

theorem initialRealPrimitive_absolutelyContinuous :
    AbsolutelyContinuousOnInterval (initialRealPrimitive T u) 0 T :=
  (realPrimitive_absolutelyContinuous T u).sub contDiffOn_const.absolutelyContinuousOnInterval

theorem initialRealPrimitive_hasDerivAt_ae [CompleteSpace E]  T
    (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (initialRealPrimitive T u) (u t) t :=
  (realPrimitive_hasDerivAt_ae T u).mono fun _ ht ↦ ht.sub_const _

variable {T} in
def initialPrimitive : CLM (TimeLp T E) (IccPath T E) where
  toFun u := ⟨(initialRealPrimitive T u ·), by
    have := initialRealPrimitive_continuous T u
    fun_prop⟩
  map_add' := map_add $ terminalPrimitive (E := E) hT - ContinuousLinearMap.const ℝ _ ∘L initialTrace hT
  map_smul' := map_smul $ terminalPrimitive (E := E) hT - ContinuousLinearMap.const ℝ _ ∘L initialTrace hT
  cont := map_continuous $ terminalPrimitive (E := E) hT - ContinuousLinearMap.const ℝ _ ∘L initialTrace hT

@[simp] theorem initialPrimitive_apply  t :
    initialPrimitive hT u t = initialRealPrimitive T u t := rfl

@[simp] theorem initialPrimitive_initial :
    initialPrimitive hT u ⟨0, le_rfl, hT⟩ = 0 := by simp

theorem initialPrimitive_eq_terminal_sub  t :
    initialPrimitive hT u t = terminalPrimitive hT u t - initialTrace hT u := rfl

variable {T} in
def initialPrimitiveTimeLp : CLEnd (TimeLp T E) :=
  pathLpOperator hT ∘L initialPrimitive hT

theorem initialPrimitiveTimeLp_ae :
    initialPrimitiveTimeLp hT u =ᵐ[timeMeasure T]
      initialRealPrimitive T u :=
  trans (pathLp_ae ..) $ ae_restrict_of_forall_mem measurableSet_Icc fun _ ht ↦ by simp [extendPath, projIcc_of_mem hT ht]

theorem initialPrimitiveTimeLp_norm_sq_le :
    ‖initialPrimitiveTimeLp hT u‖ ^ 2 ≤ T ^ 2 / 2 * norm u ^ 2 :=
  le_of_le_of_eq (pathLp_sq_le_half T hT (continuous_mul_const _) fun t ↦ by simpa [initialRealPrimitive_eq_integral, integral_symm 0 t] using integral_norm_sq_le u t.2.1) $ by simp
theorem initialPrimitiveTimeLp_eq_primitive_of_trace_zero
    (hu : initialTrace hT u = 0) :
    initialPrimitiveTimeLp hT u = primitiveTimeLp hT u :=
  congrArg (pathLpOperator hT) $ ext fun _ ↦ sub_eq_self.2 hu
variable {T} in
def constantFieldOperator : CLM E (TimeLp T E) :=
  pathLpOperator hT ∘L const ℝ _

theorem constantFieldOperator_ae (x : E) :
    constantFieldOperator hT x =ᵐ[timeMeasure T] fun _ ↦ x :=
  pathLp_ae ..
end EulerInitialTimePrimitive
end
variable [InnerProductSpace ℝ E]
open EulerTerminalTimePrimitive
/-- The fixed reference transverse plane. -/
abbrev EulerTransverseFrameCoordinates.referencePlane (m0 : E) : Submodule ℝ E := (ℝ ∙ m0)ᗮ
namespace EulerTimeWeakDerivative

theorem absolutelyContinuous_inner {a b} {f g : ℝ → E}
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪f t, g t⟫) a b :=
  clm_apply_absolutelyContinuous (A := innerSL ℝ ∘ f) (clm_apply_absolutelyContinuous contDiffOn_const.absolutelyContinuousOnInterval hf) hg

variable [CompleteSpace E] (T) (hT : 0 ≤ T) (c : E) (f v : TimeLp T E)
theorem primitive_inner_identity :
    ⟪primitiveTimeLp hT f, v⟫ + ⟪f, primitiveTimeLp hT v⟫ =
      -⟪initialTrace hT f, initialTrace hT v⟫ := by
  have h := (absolutelyContinuous_inner (realPrimitive_absolutelyContinuous T f) $ realPrimitive_absolutelyContinuous T v).integral_deriv_eq_sub
  simp [integral_of_le hT, ← integral_Icc_eq_integral_Ioc] at h
  refine (integral_add (integrable_inner _ _) $ integrable_inner _ _).symm.trans $ (MeasureTheory.integral_congr_ae ?_).trans h
  filter_upwards [primitiveTimeLp_ae T hT f, primitiveTimeLp_ae T hT v,
    realPrimitive_hasDerivAt_ae T f, realPrimitive_hasDerivAt_ae T v] with t hf hv hdf hdv
  exact hf ▸ hv ▸ (hdf.inner ℝ hdv).deriv.symm

theorem primitive_inner_zero_trace (hv : initialTrace hT v = 0) :
    ⟪primitiveTimeLp hT f, v⟫ = -⟪f, primitiveTimeLp hT v⟫ :=
  eq_neg_of_add_eq_zero_left $ by simpa [hv] using primitive_inner_identity T hT f v

variable {T} in
def constantField :=
  pathLp hT $ const _ c

omit [InnerProductSpace ℝ E] [CompleteSpace E] in

theorem constantField_ae :
    constantField hT c =ᵐ[timeMeasure T] fun _ ↦ c :=
  pathLp_ae ..

theorem constantField_inner :
    ⟪constantField hT c, v⟫ = -⟪c, initialTrace hT v⟫ := by
  simp [initialTrace_eq_neg_integral, ← integral_inner $ (Lp.memLp v).integrable one_le_two]
  exact integral_congr_ae $ (constantField_ae ..).mono fun t ht ↦ congrArg (⟪·, v t⟫) ht

/-- The initial trace of a constant derivative is its value times minus the length. -/
theorem initialTrace_constantField :
    initialTrace hT (constantField hT c) = (-T) • c := by
  rw [initialTrace_eq_neg_integral, integral_congr_ae $ constantField_ae ..]
  simp [ timeMeasure, hT]

theorem rep_core {p h : TimeLp T E} {c} (hc : p = primitiveTimeLp hT h + constantField hT c) :
    let η := (realPrimitive T h · + c)
    AbsolutelyContinuousOnInterval η 0 T ∧ p =ᵐ[timeMeasure T] η ∧ ∀ᵐ t ∂timeMeasure T, HasDerivAt η (h t) t :=
  ⟨by simpa [AbsolutelyContinuousOnInterval] using realPrimitive_absolutelyContinuous T h, hc ▸ (coeFn_add _ _).trans ((primitiveTimeLp_ae ..).add $ constantField_ae ..), (realPrimitive_hasDerivAt_ae T h).mono fun _ ht ↦ ht.add_const c⟩

theorem weak_derivative_eq_primitive_add_constant (T : ℝ) (hT : 0 < T) (p h : TimeLp T E) (hweak : ∀ v, initialTrace hT.le v = 0 → inner ℝ p v = -⟪h, primitiveTimeLp hT.le v⟫) :
    ∃ c, p = primitiveTimeLp hT.le h + constantField hT.le c := by
  have h0 := le_of_lt hT
  let c := (-T)⁻¹ • initialTrace h0 (p - primitiveTimeLp h0 h)
  refine ⟨c, eq_add_of_sub_eq' $ sub_eq_zero.1 $ (inner_self_eq_zero (𝕜 := ℝ)).1 ?_⟩
  simp only [inner_sub_left, hweak, primitive_inner_zero_trace, constantField_inner, (by simp [c, initialTrace_constantField, ne_of_gt hT] : initialTrace h0 (p - primitiveTimeLp h0 h - constantField h0 c) = 0)]
  simp

end EulerTimeWeakDerivative
end
variable [NormedSpace ℝ E]
open EulerTerminalTimePrimitive
section
variable [NormedAddCommGroup F] [NormedSpace ℝ F] (T) (hT : 0 ≤ T) (A A' : IccPath T (CLM E F))
namespace EulerTimeH1FieldProduct
variable (hA : IccPath.HasDerivative hT A A') (p q : TimeLp T E) {η : ℝ → E}
variable {T} in
def fieldProductDerivative :=
  timeMultiplier hT A' p + timeMultiplier hT A q

theorem fieldProductDerivative_ae :
    fieldProductDerivative hT A A' p q =ᵐ[timeMeasure T]
      fun t ↦ extendPath hT A' t (p t) + extendPath hT A t (q t) :=
  (coeFn_add _ _).trans $ (timeMultiplier_ae ..).add $ timeMultiplier_ae ..

include hA

theorem operatorPath_hasDerivAt_ae :
    ∀ᵐ t ∂timeMeasure T,
      HasDerivAt (extendPath hT A) (extendPath hT A' t) t := by
  filter_upwards [ae_Ioo T] with t ht
  simpa [extendPath, projIcc_of_mem hT $ Ioo_subset_Icc_self ht] using (hA ⟨t, Ioo_subset_Icc_self ht⟩).hasDerivAt $ Icc_mem_nhds ht.1 ht.2

theorem fieldProduct_h1 (hy : AbsolutelyContinuousOnInterval η 0 T)
    (hp : p =ᵐ[timeMeasure T] η)
    (hyder : ∀ᵐ t ∂timeMeasure T, HasDerivAt η (q t) t) :
    AbsolutelyContinuousOnInterval (fun t ↦ extendPath hT A t $ η t) 0 T ∧
      timeMultiplier hT A p =ᵐ[timeMeasure T]
        (fun t ↦ extendPath hT A t $ η t) ∧
      ∀ᵐ t ∂timeMeasure T,
        HasDerivAt (fun r ↦ extendPath hT A r $ η r)
          (fieldProductDerivative hT A A' p q t) t :=
  ⟨clm_apply_absolutelyContinuous (LipschitzOnWith.absolutelyContinuousOnInterval $ uIcc_of_le hT ▸ (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (C := nnnorm A') (f' := extendPath hT A') (fun t ht ↦ by simpa [extendPath, projIcc_of_mem hT ht] using hA ⟨t, ht⟩) fun t _ ↦ norm_coe_le_norm _ _) hy,
    trans (timeMultiplier_ae ..) $ hp.mono fun _ ↦ congrArg _,
    by filter_upwards [operatorPath_hasDerivAt_ae T hT A A' hA, hp, hyder, fieldProductDerivative_ae T hT A ..] with t hAt hp' hy' hprod
       exact hprod ▸ hp' ▸ hAt.clm_apply hy'⟩
end EulerTimeH1FieldProduct
open EulerTimeH1FieldProduct
namespace EulerTimeH1OperatorProduct

variable {T} in
def productDerivative :=
  timeMultiplier hT A' ∘L primitiveTimeLp hT + timeMultiplier hT A

variable [CompleteSpace E] [CompleteSpace F] (hA : IccPath.HasDerivative hT A A') (u : TimeLp T E)
include hA
theorem terminalPrimitive_productDerivative t :
    terminalPrimitive hT (productDerivative hT A A' u) t =
      A t (terminalPrimitive hT u t) :=
  have H := fieldProduct_h1 T hT A A' hA _ u (realPrimitive_absolutelyContinuous T u) (primitiveTimeLp_ae ..) $ realPrimitive_hasDerivAt_ae T u
  (eq_realPrimitive_of_ac_hasDerivAt_ae T hT _ _ H.1 H.2.2 (by simp) t t.2).symm.trans $ by simp [extendPath]

theorem primitiveTimeLp_productDerivative :
    primitiveTimeLp hT (productDerivative hT A A' u) =
      timeMultiplier hT A (primitiveTimeLp hT u) :=
  (congrArg (pathLp hT) $ ext $ terminalPrimitive_productDerivative T hT A A' hA u).trans $ pathLp_timePathApply ..

theorem initialTrace_productDerivative :
    initialTrace hT (productDerivative hT A A' u) =
      A ⟨0, le_rfl, hT⟩ (initialTrace hT u) :=
  terminalPrimitive_productDerivative _ _ _ _ hA _ _

end EulerTimeH1OperatorProduct
end
namespace EulerInitialTimePrimitive
open EulerTimeH1FieldProduct
variable [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (T) (hT : 0 ≤ T) (A A1 : IccPath T (CLM E F)) (hd : IccPath.HasDerivative hT A A1) (u : TimeLp T E) (x : E) (t : EvolutionInterval T)
variable {T} in
def initialProductDerivative :=
  timeMultiplier hT A1 ∘L initialPrimitiveTimeLp hT + timeMultiplier hT A

include hd in
theorem initialPrimitive_initialProductDerivative :
    initialPrimitive hT (initialProductDerivative hT A A1 u) t =
      A t (initialPrimitive hT u t) :=
  have H := fieldProduct_h1 T hT A _ hd _ u (initialRealPrimitive_absolutelyContinuous T u) (initialPrimitiveTimeLp_ae ..) $ initialRealPrimitive_hasDerivAt_ae T u
  have he := eq_realPrimitive_of_ac_hasDerivAt_ae T hT (initialProductDerivative hT A A1 u) _ (H.1.sub contDiffOn_const.absolutelyContinuousOnInterval) (H.2.2.mono fun _ h ↦ h.sub_const _) $ sub_self _
  by simp [initialRealPrimitive, ← he, ← he 0 ⟨le_rfl, hT⟩, extendPath]

theorem initialPrimitive_constantFieldOperator :
    initialPrimitive hT (constantFieldOperator hT x) t = t.1 • x := by
  simp [initialRealPrimitive_eq_integral, integral_congr_ae_restrict $ ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans $ uIcc_subset_Icc ⟨le_rfl, hT⟩ t.2) $ (zeroExtension_ae T _).trans $ constantFieldOperator_ae ..]
end EulerInitialTimePrimitive
end

-- Merged_AngleMeanZeroPrimitive
section
variable [NormedSpace ℝ E] [CompleteSpace E]
namespace EulerAngleMeanZeroPrimitive
variable (P) (hP : P ≠ 0) (f : ℝ → E) (hf : Continuous f) (hper : Periodic f P) (hmean : ∫ θ in 0..P, f θ = 0) (θ : ℝ)

def rawPrimitive := ∫ s in 0..θ, f s

def primitive :=
  rawPrimitive f θ - P⁻¹ • ∫ s in 0..P, rawPrimitive f s

include hf
theorem primitive_hasDerivAt :
    HasDerivAt (primitive P f) (f θ) θ :=
  (hf.integral_hasStrictDerivAt 0 θ).hasDerivAt.sub_const _

include hper hmean
section
omit [CompleteSpace E]
theorem rawPrimitive_periodic : Periodic (rawPrimitive f) P := fun θ ↦ by
  simp [rawPrimitive, hper.intervalIntegral_add_eq_add 0 θ hf.intervalIntegrable, hmean]

theorem primitive_periodic :
    Periodic (primitive P f) P := fun θ ↦ by
  simp [primitive, rawPrimitive_periodic P f hf hper hmean θ]
end

include hP

-- Merged_AnglePrimitiveKernel
/-- This formula realizes the angular primitive as an integral of translations. -/
theorem primitive_eq_translation_kernel :
    primitive P f θ = P⁻¹ • ∫ s in 0..P, s • f (θ+s) := by
  have hq := primitive_periodic P f hf hper hmean
  simp [integral_smul_deriv_eq_deriv_smul (fun x _ ↦ hasDerivAt_id' x) (fun x _ ↦ (primitive_hasDerivAt P f hf _).comp_const_add θ x) intervalIntegrable_const $ (hf.comp $ continuous_const_add θ).intervalIntegrable _ _, hq θ, hq.intervalIntegral_add_eq θ 0, (by
    unfold primitive rawPrimitive
    simp [integral_sub ((continuous_primitive hf.intervalIntegrable 0).intervalIntegrable _ _) intervalIntegrable_const, hP] : intervalIntegral (primitive P f) 0 P volume = 0), hP]

-- Merged_AnglePrimitiveParity
/-- Reflection of the argument contributes one minus sign to a primitive. -/
theorem primitive_reflection :
    primitive P (fun θ ↦ -f (-θ))=(primitive P f $ -·) := by
  have := primitive_eq_translation_kernel P hP f hf
  have h := (rawPrimitive_periodic P f hf hper hmean).intervalIntegral_add_eq (-P) 0
  have hR  θ : rawPrimitive (fun θ ↦ -f (-θ)) θ = rawPrimitive f (-θ) := by
    simp [rawPrimitive, ← integral_symm]
  ext
  simp_all [primitive]
end EulerAngleMeanZeroPrimitive

end
namespace EulerAngleMeanZeroPrimitive

-- Merged_AnglePrimitiveMap
variable [NormedSpace ℝ E] [CompleteSpace E] [CompleteSpace F] {L : CLM E F}

theorem primitive_map  P  f (hf : Continuous f)  θ :
    L (primitive P f θ) = primitive P (L $ f ·) θ := by
  simp [primitive, rawPrimitive, ← intervalIntegral_comp_comm L, hf.intervalIntegrable, (continuous_primitive ..).intervalIntegrable]

-- Merged_AnglePrimitiveSpatialRegularity
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] (P : ℝ) (F : X × ℝ → E) (hF : ContDiff ℝ ∞ F)
include hF
theorem integral_contDiff b : ContDiff ℝ ∞ (∫ t in 0..b, curry F · t) :=
  contDiff_infty.mpr fun n ↦ by
    induction n generalizing E
    exact contDiff_zero.2 $ continuous_parametric_intervalIntegral_of_continuous' (by exact hF.continuous) 0 b
    rename_i ih _ _ _
    have hD := (contDiff_infty_iff_fderiv.mp hF).2.clm_comp $ contDiff_const (c := inl ℝ X ℝ)
    refine contDiff_succ_iff_hasFDerivAt.mpr ⟨_, ih _ hD, fun x ↦
      let ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod isCompact_uIcc).exists_bound_of_continuousOn hD.continuous.continuousOn
      hasFDerivAt_integral_of_dominated_of_fderiv_le'' (closedBall_mem_nhds x one_pos)
      (univ_mem' fun _ ↦ hF.continuous.curry_right.aestronglyMeasurable)
      (hF.continuous.curry_right.intervalIntegrable 0 b)
      hD.continuous.curry_right.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_uIoc fun t ht y hy ↦ hC _ ⟨hy, uIoc_subset_uIcc ht⟩) intervalIntegrable_const
      $ univ_mem' fun t y _ ↦ (hF.differentiable nofun _).hasFDerivAt.comp y $ hasFDerivAt_prodMk_left y t⟩

theorem primitive_joint_contDiff :
    ContDiff ℝ ∞ fun p : X × ℝ ↦ primitive P (fun θ ↦ F (p.1,θ)) p.2 :=
  have h (f : ℝ → E) θ : rawPrimitive f θ = θ • ∫ s in 0..1, f (θ*s) := by simp [rawPrimitive]
  have hr : ContDiff ℝ ∞ fun p ↦ rawPrimitive (fun θ ↦ F _) _ := by
    simpa [h, Pi.smul_def'] using contDiff_snd.smul $ integral_contDiff _ (hF.comp $ contDiff_fst.fst.prodMk $ contDiff_fst.snd.mul contDiff_snd) 1
  hr.sub $ contDiff_const.smul $ (integral_contDiff _ hr P).comp contDiff_fst

end EulerAngleMeanZeroPrimitive

-- Merged_TransverseGramPath
section

variable {U E : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
namespace EulerTransverseGramInverse
def realAdjoint  :=
  ({ toFun Q := Q.adjoint
     map_add' := map_add adjoint
     map_smul' := by simp } :
      LinMap (CLM U E) $ CLM E U).mkContinuous 1 fun Q ↦ by simp

variable (Q : CLM U E) (c) (hc : 0 < c) (hQ : ∀ x, c * norm x ^ 2 ≤ ‖Q x‖ ^ 2) (x : U)
def gram  := Q.adjoint.comp Q

variable {Q c}
include hQ in
theorem gram_coercive :
    c * norm x ^ 2 ≤ ⟪gram Q x, x⟫ := by
  simpa [gram, adjoint_inner_left] using hQ x

def gramInverse :=
  coerciveInverse c hc $ gram_coercive hQ

theorem gram_inverse_apply :
    gram Q (gramInverse hc hQ x) = x :=
  operator_inverse_apply ..

theorem inverse_gram_apply :
    gramInverse hc hQ (gram Q x) = x :=
  inverse_operator_apply ..

theorem gramInverse_norm :
    ‖gramInverse hc hQ‖ ≤ c⁻¹ :=
  coerciveInverse_norm_le ..

def frameLeftInverse  :=
  (gramInverse hc hQ).comp Q.adjoint

theorem frameLeftInverse_apply :
    frameLeftInverse hc hQ (Q x) = x :=
  inverse_gram_apply hc hQ x

end EulerTransverseGramInverse
open EulerTransverseGramInverse ContinuousMap
variable (T) (Q Q1 Q2 : IccPath T (CLM U E)) (c) (hc : 0 < c) (hQ : ∀ t x, c * norm x ^ 2 ≤ ‖Q t x‖ ^ 2) (hT : 0 ≤ T) (hd : IccPath.HasDerivative hT Q Q1)
namespace EulerTransverseGramInverse
def adjointPath :
    IccPath T (CLM E U) :=
  ⟨fun t ↦ (Q t).adjoint, by fun_prop⟩

theorem timeMultiplier_adjoint (hT : 0 ≤ T) (Q : IccPath T $ CLM U E) :
    (timeMultiplier hT Q).adjoint = timeMultiplier hT (adjointPath T Q) :=
  ext fun u ↦ ext_inner_right ℝ fun v ↦ by
    simp [adjoint_inner_left]
    refine integral_congr_ae ?_
    filter_upwards [timeMultiplier_ae T hT Q v, timeMultiplier_ae T hT (adjointPath T Q) u] with t hQ hQT
    exact hQ ▸ hQT ▸ (adjoint_inner_left ..).symm
end EulerTransverseGramInverse
namespace EulerTransverseGramPath
section
variable {Q : ℝ → CLM U E} {Q1 : CLM U E}
theorem hasDerivWithinAt_adjoint {s t} (hQ : HasDerivWithinAt Q Q1 s t) :
    HasDerivWithinAt (adjoint ∘ Q) Q1.adjoint s t :=
  realAdjoint.hasFDerivAt.comp_hasDerivWithinAt t hQ

variable (Q Q1)
theorem hasDerivWithinAt_gram  s  t (hQ : HasDerivWithinAt Q Q1 s t) :
    HasDerivWithinAt (gram $ Q ·)
      (Q1.adjoint.comp (Q t) + (Q t).adjoint.comp Q1) s t :=
  (hasDerivWithinAt_adjoint hQ).clm_comp hQ
end

def gramPath : IccPath T (CLEnd U) :=
  ⟨(gram $ Q ·),
    by fun_prop [gram]⟩

def gramDerivativePath : IccPath T (CLEnd U) :=
  ⟨fun t ↦ (Q1 t).adjoint.comp (Q t) + (Q t).adjoint.comp (Q1 t), by fun_prop⟩

variable {T Q c} in
def gramInversePath :=
  mk (gramInverse hc $ hQ ·) $ continuous_iff_continuousAt.2 fun t ↦ by
    have h := gram_coercive $ hQ t
    simp_rw [gramInverse, coerciveInverse_eq_ringInverse]
    refine (NormedRing.inverse_continuousAt (coerciveEquiv c hc h).toUnit).comp_of_eq (gramPath T Q).continuous.continuousAt ?_
    ext
    exact symm $ coerciveEquiv_apply _ c hc h _

def gramInverseDerivativePath :=
  mk (fun t ↦ -(gramInversePath hc hQ t).comp
      ((gramDerivativePath T Q Q1 t).comp $ gramInversePath hc hQ t)) $ by fun_prop

variable {T} in
def frameLeftInversePath : IccPath T (CLM E U) :=
  ⟨fun t ↦ (gramInversePath hc hQ t).comp (Q t).adjoint, by fun_prop⟩

def frameLeftInverseDerivativePath : IccPath T (CLM E U) :=
  ⟨fun t ↦ (gramInverseDerivativePath T Q Q1 c hc hQ t).comp (Q t).adjoint +
      (gramInversePath hc hQ t).comp (Q1 t).adjoint, by fun_prop⟩

include hd

theorem gramInversePath_hasDerivWithinAt t :
    HasDerivWithinAt (extendPath hT $ gramInversePath hc hQ)
      (gramInverseDerivativePath T Q Q1 c hc hQ t) (EvolutionInterval T) t := by
  have h := gram_coercive $ hQ t
  have := (hasFDerivAt_ringInverse (coerciveEquiv c hc h).toUnit).comp_hasDerivWithinAt_of_eq _ (hasDerivWithinAt_gram _ _ _ t $ hd t) $ by
    ext
    simp [extendPath]
    exact coerciveEquiv_apply _ c hc h _
  simpa [extendPath, gramInversePath, gramInverse, coerciveInverse_eq_ringInverse]

theorem frameLeftInversePath_hasDerivWithinAt  t :
    HasDerivWithinAt (extendPath hT $ frameLeftInversePath Q c hc hQ)
      (frameLeftInverseDerivativePath T Q Q1 c hc hQ t) (EvolutionInterval T) t := by
  have := (gramInversePath_hasDerivWithinAt T Q _ c hc hQ hT hd t).clm_comp $ hasDerivWithinAt_adjoint $ hd t
  simpa [extendPath]
end EulerTransverseGramPath
namespace EulerTransverseStrongAlgebra
variable {T} in
def mixedPath : IccPath T (CLEnd U) :=
  ⟨fun t ↦ (Q t).adjoint.comp $ Q1 t, by fun_prop⟩

def mixedDerivativePath : IccPath T (CLEnd U) :=
  ⟨fun t ↦ (Q1 t).adjoint.comp (Q1 t) + (Q t).adjoint.comp (Q2 t), by fun_prop⟩

theorem inverse_momentum_identity {Q Q1 : CLM U E}
    c hc hQ
    ξ v u (hu : u = Q1 ξ + Q v) :
    gramInverse (Q := Q) (c := c) hc hQ (adjoint Q u - adjoint Q (Q1 ξ)) = v := by
  simpa [hu, gram] using inverse_gram_apply ..

end EulerTransverseStrongAlgebra
end

-- Merged_TransverseNormalResidual

/-!
# Recovering the transverse normal residual

A residual annihilated by the adjoint of a frame spanning `m⊥` is exactly its
normal component. Applying this elementary Hilbert-space fact to the proved
projected coordinate equation gives the pressure coefficient in equation (11).
-/

open EulerTransverseGramInverse in
/-- Equation (10), together with `Q_t = M Q`, gives the exact source pressure
coefficient and velocity equation (11). No pressure residual is assumed. -/
theorem EulerTransverseNormalResidual.physical_velocity_balance {E} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {U} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U] [CompleteSpace E] Q Q₁ {M : CLEnd E}
     m (hm : m ≠ 0)
    (hTangent : ∀ x, ⟪m, Q x⟫ = 0)
    (hRange : ∀ η, inner ℝ m η = 0 → ∃ x : U, Q x = η)
    (hflow : Q₁ = M.comp Q) v a  f
    (heq : gram Q a = Q.adjoint (f - (2 : ℝ) • Q₁ v)) :
    Q₁ v + Q a + M (Q v) +
      ((inner ℝ m f - 2 * ⟪m, M (Q v)⟫) / norm m^2) • m = f := by
  subst hflow
  have H  w (h1 : inner ℝ m w = 0) (h2 : ∀ y, ⟪w, Q y⟫ = 0) : w = 0 := by
    rcases hRange w h1 with ⟨x, rfl⟩
    exact inner_self_eq_zero.1 $ h2 x
  refine sub_eq_zero.1 $ H _ ?_ fun y ↦ ?_
  simp [inner_sub_right, inner_add_right, real_inner_smul_right, hTangent]
  field_simp
  ring
  have := congrArg (inner ℝ · y) heq
  simp [gram, adjoint_inner_left, inner_sub_left, inner_add_left, real_inner_smul_left, hTangent] at *
  linarith
