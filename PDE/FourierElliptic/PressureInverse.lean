import PDE.Sobolev.CylinderSobolevSpace
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Sobolev pressure inverse and nonlinear product estimates

Sobolev and weighted convolutions, the H⁶ inverse of the variable-coefficient pressure operator,
coefficient-pressure bounds, gradient and Sobolev reflections, H⁶ nonlinear product estimates,
mixed H⁵ products and transport commutator bounds.
-/

noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset

open EulerLiftedPressure EulerMetricTransport EulerLiftedGradientSpace EulerPressureSpatialRegularity MeasureTheory Set EulerSpatialSobolevInverse Real EulerCylinderSobolev Fin ProbabilityTheory EulerJetProductBounds EulerSmoothSobolev EulerLiftedCurl EulerMollifierUniform Submodule Subtype Function
open scoped Topology ENNReal NNReal
open Classical (choice)
set_option maxHeartbeats 500000

variable {q : ℕ}
open EulerCylinderSobolevSpace

-- Merged_H6PressureInverse
open EulerPacketWeights False Fintype EulerSobolevConvolution EulerCylinderReflection SpatialJet CoefficientJet Nat

variable {directions : Fin 4 → LiftTangent}
namespace EulerWeightedConvolution

theorem fact_le j l : (l ! * j ! : ℝ) ≤ (l + j)! := mod_cast le_of_dvd (factorial_pos _) $ factorial_mul_factorial_dvd_factorial_add _ _

variable {ρ : ℝ} (hr : 0 < ρ)
include hr
/-- The ordinary Gevrey-two product weight is submultiplicative after paying the binomial coefficient. -/
theorem unshifted_product_term j l :
    weight ρ (j+l) * (j+l).choose l ≤ weight ρ l * weight ρ j := by
  have := fact_le j l
  rw [add_comm, cast_add_choose]
  simp [weight]
  field_simp
  rw [mul_assoc, mul_assoc, ← pow_add, mul_comm]
  gcongr

theorem shifted_term j l :
    (j + l + 1 : ℕ) * weight ρ (j + l + 1) * (j + l).choose l ≤
      weight ρ l * ((j + 1 : ℕ) * weight ρ (j + 1)) := by
  have hC := fact_le (j + 1) l
  rw [add_comm j, cast_add_choose]
  simp [weight, factorial_succ, ← add_assoc] at *
  field_simp at *
  have := mul_le_mul_of_nonneg_left hC $ pow_nonneg hr.le $ l + j + 1
  ring_nf at *
  linarith

theorem ext_term j l :
    weight ρ (j + l + 1) * (j + l + 1).choose (l + 1) ≤
      weight ρ (l + 1) * (ρ⁻¹ * (j + 1) * weight ρ (j + 1)) := by
  have hC : (j + 1 : ℝ) ≤ (j + l + 1).choose j := mod_cast le_trans (choose_succ_self_right j).ge $ choose_le_choose j $ by omega
  rw [add_assoc, ← choose_symm_add, cast_add_choose] at *
  simp [weight, factorial_succ] at *
  field_simp at *
  have := mul_le_mul_of_nonneg_left hC $ pow_nonneg hr.le $ j + l + 2
  ring_nf at *
  linarith

section
variable {v u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (N) {A B : ℕ → ℝ} (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n)
include hu hA hB
omit hr in
/-- The actual binomial product convolution is bounded in unshifted Gevrey sums with constant one. -/
theorem wprod_le {w : ℕ → ℝ} {c : ℕ → ℕ → ℝ} (hw : ∀ n, 0 ≤ w n)
    (hvu : ∀ j l, j + l < N → v (j+l) * c (j+l) l ≤ w l * u j) :
    (∑ n ∈ range N, v n * ∑ l ∈ range (n + 1), c n l * A l * B (n - l)) ≤
      (∑ l ∈ range N, w l*A l)*(∑ j ∈ range N, u j*B j) := by
  rw [Finset.sum_mul_sum]
  refine le_trans ?_ $ sum_le_sum fun m _ ↦ sum_le_sum_of_subset_of_nonneg (range_mono $ sub_le N m) fun k _ _ ↦ by positivity [hw m, hA m, hu k, hB k]
  rw [← sum_range_diag_flip]
  simp [mul_sum]
  refine sum_le_sum fun n hn ↦ sum_le_sum fun l hl ↦ ?_
  nlinarith [mul_nonneg (hA l) $ hB $ n-l, Nat.sub_add_cancel (mem_range_succ_iff.1 hl) ▸ hvu (n-l) l (by grind)]

theorem cprod_le
    (hvu : ∀ j l, v (j + l + 1) * (j + l + 1).choose (l + 1) ≤ weight ρ (l + 1) * u j) :
    (∑ n ∈ range (N + 1), v n * commutatorConvolution A B n) ≤
      (∑ l ∈ range N, weight ρ (l + 1) * A (l + 1)) * ∑ j ∈ range N, u j * B j := by
  rw [sum_range_succ']
  simp [commutatorConvolution_eq_sum]
  exact wprod_le hu N (hA ·.succ) hB (weight_pos hr ·.succ |>.le) fun j l _ ↦ hvu j l
end

variable (ρ)
theorem unshifted_product_sum  N {A B}
    (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n) :
    (∑ n ∈ range (N+1), weight ρ n * leibnizConvolution A B n) ≤
      (∑ l ∈ range (N+1), weight ρ l*A l)*(∑ j ∈ range (N+1), weight ρ j*B j) :=
  have h := (weight_pos hr · |>.le)
  wprod_le h _ hA hB h fun j l _ ↦ unshifted_product_term hr j l

end EulerWeightedConvolution
open EulerWeightedConvolution
namespace EulerH6Pressure

abbrev SJet := @SpatialJet
abbrev CJet := @CoefficientJet

def CoefficientJet.restrict {s A} (K : CJet directions s A) q (hq : q ≤ s) : CJet directions q A :=
  match q, K, hq with
  | 0, _, _ => .zero A
  | _ + 1, .zero _, h => elim $ by omega
  | q + 1, .succ dA lower hd, _ => .succ dA (fun i ↦ restrict (lower i) q $ by omega) hd
termination_by s

open Classical in
def sobolevSize q f := if h : ∃ u : SobolevSpace q, value u = f then sumNorm h.choose else 0

theorem sumNorm_eq_size (u : SobolevSpace q) :
    sumNorm u = sobolevSize q (value u) := by
  rw [sobolevSize, dite_eq_left ⟨u, rfl⟩]
  generalize_proofs _ _ h
  rw [value_injective h.choose_spec]

@[simp] theorem sobolevSize_order_zero (f : LiftL2) : sobolevSize 0 f = norm f := by
  rw [← value_ofJet $ SpatialJet.zero f, ← sumNorm_eq_size]
  simp [sumNorm, Fintype.sum_sigma, ofJet, value, emptyWord]

def blockNorm {s f} (J : SJet directions s f) q n :=
  ∑ r ∈ range (q + 1), levelNorm J (n + r)

def coefficientBlock {s A} (K : CJet directions s A) q n :=
  2 ^ q * ∑ r ∈ range (q + 1), boundLevel K (n + r)

section
variable (q) {A B : ℕ → ℝ} (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n)
include hA hB

theorem base_convolution_bound :
    (∑ r ∈ range (q + 1), leibnizConvolution A B r) ≤
      2 ^ q * (∑ l ∈ range (q + 1), A l) * (∑ j ∈ range (q + 1), B j) := by
  simpa [leibnizConvolution, ← mul_sum] using wprod_le (v := 1) (w := fun _ ↦ 2 ^ q) (fun _ ↦ zero_le_one) _ hA hB (fun _ ↦ by positivity) fun j l h ↦ by
    simp
    exact_mod_cast le_trans (choose_le_two_pow ..) $ pow_le_pow_right₀ one_le_two $ by omega
end

variable {s q n : ℕ} {A}
theorem coefficientBlock_nonneg (K : CJet directions s A) : 0 ≤ coefficientBlock K q n :=
  mul_nonneg (by positivity) $ sum_nonneg fun _ _ ↦ boundLevel_nonneg K

theorem coefficientBlock_succ {dA lower hd} q n :
    coefficientBlock (succ dA lower hd : CJet directions (s + 1) A) q (n + 1) = ∑ i, coefficientBlock (lower i) q n := by
  simp_rw [coefficientBlock, add_right_comm, boundLevel, mul_sum]
  exact sum_comm

variable {f} (K : CJet directions s A) (J : SJet directions s f)
theorem blockNorm_nonneg : 0 ≤ blockNorm J q n :=
  sum_nonneg fun _ _ ↦ levelNorm_nonneg J

theorem blockNorm_succ (J : SJet directions (s + 1) f) q n :
    blockNorm J q (n + 1) = match J with | .succ _ lower _ => ∑ i, blockNorm (lower i) q n := by
  cases J
  unfold blockNorm
  simp_rw [add_right_comm, levelNorm]
  exact sum_comm

theorem blockNorm_eq_word_sizes {s q n f} (J : SJet standardDirection s f) (h : n + q ≤ s) :
    blockNorm J q n = ∑ w : Fin n → Fin 4, sobolevSize q (J.word w) := by
  induction n generalizing s f
  · simp only [blockNorm, zero_add, levelNorm_eq_words]
    have he := sumNorm_eq_size $ restrictOperator (show q ≤ s by omega) $ ofJet J
    rw [value_restrictOperator, value_ofJet] at he
    rw [Fintype.sum_unique, word_zero, ← he, sumNorm, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
    rfl
  rename_i n ih
  cases J
  omega
  rw [blockNorm_succ, sum_word_snoc]
  exact sum_congr rfl fun i _ ↦ (ih _ $ by omega).trans $ sum_congr rfl fun w _ ↦ by rw [word_succ, snoc_last, init_snoc]

theorem blockNorm_add_le {g} {J : SJet directions s f} {K : SJet directions s g} :
    blockNorm (add J K) q n ≤ blockNorm J q n + blockNorm K q n := by
  unfold blockNorm
  rw [← sum_add_distrib]
  gcongr
  apply levelNorm_add_le

theorem multiply_blockNorm_bound (h : n + q ≤ s) :
    blockNorm (multiply K J) q n ≤
      leibnizConvolution (coefficientBlock K q) (blockNorm J q) n := by
  induction n generalizing s A f
  simpa [leibnizConvolution, blockNorm, coefficientBlock] using le_trans (sum_le_sum fun r hr ↦ multiply_levelNorm_le K J $ by grind)
    $ base_convolution_bound q (fun _ ↦ boundLevel_nonneg K) fun _ ↦ levelNorm_nonneg J
  rename_i n ih
  cases s
  omega
  cases K
  cases J
  rw [multiply, blockNorm_succ, ← one_mul $ leibnizConvolution .., ← product_step n (coefficientBlock_succ q) $ blockNorm_succ (.succ ..) q]
  refine sum_le_sum fun i _ ↦ le_trans blockNorm_add_le $ add_le_add (le_of_le_of_eq (ih _ _ $ by omega) ?_) $ le_of_le_of_eq (ih _ _ $ by omega) ?_
  all_goals simp (disch := simp_all; omega) [leibnizConvolution, coefficientBlock, blockNorm, boundLevel_truncate, levelNorm_truncate]

theorem coefficient_restrict_level  {s q n A}
    {K : CJet directions s A} hq (hn : n ≤ q) :
    boundLevel (CoefficientJet.restrict K q hq) n = boundLevel K n := by
  fun_induction CoefficientJet.restrict K q hq generalizing n
  all_goals cases n
  all_goals simp_all [boundLevel]

end EulerH6Pressure
open EulerH6Pressure CoefficientJet SpatialJet

namespace EulerSobolevCoefficientPressure
open EulerCoerciveProjection Ring SmoothCoefficient

theorem blockNorm_wordSum {s q n} u (h : n+q ≤ s) :
    blockNorm (toJet u) q n = ∑ w, sumNorm (wordAtLevel q n w h u) := by
  simp [blockNorm_eq_word_sizes _ h, sumNorm_eq_size, toJet_word u $ le_of_add_le_left h]

def mkLiftOp q (A : CLEnd LiftL2)
    (Jmap : ∀ {f}, SpatialJet standardDirection q f → SpatialJet standardDirection q (A f))
    C (hC : 0 ≤ C) (hJ : ∀ {f} J, (Jmap (f := f) J).sobolevNorm ≤ C * J.sobolevNorm) :
    CLEnd (SobolevSpace q) :=
  LinearMap.mkContinuous
    ⟨⟨fun u ↦ ofJet $ Jmap $ toJet u, fun u v ↦ value_injective $ by simp [value, ofJet, emptyWord]⟩, fun r u ↦ value_injective $ by simp [value, ofJet, emptyWord]⟩
    (C * Fintype.card (SobolevWord q)) fun u ↦ (norm_le_sumNorm $ ofJet $ Jmap $ toJet u).trans $ by
      rw [sumNorm_ofJet, mul_assoc]
      exact (hJ _).trans $ mul_le_mul_of_nonneg_left ((sumNorm_eq_jet u).symm.trans_le $ sumNorm_le_card_norm u) hC

section
variable {A} (K : CoefficientJet standardDirection q A) (κ m c) (hc : 0 < c) (hpos : ∀ x v, c * norm v ^ 2 ≤ ⟪A x v, v⟫)
def coefficientSobolevOperator :=
  mkLiftOp q A.operator (multiply K) K.productConstant K.productConstant_nonneg $ multiply_norm_le K

@[simp]
theorem coefficientSobolevOperator_value u :
    value (coefficientSobolevOperator K u) = A.operator (value u) := value_ofJet _

theorem coefficientSobolevOperator_word u {n} (hn : n ≤ q)
    w :
    word (coefficientSobolevOperator K u) hn w = (multiply K $ toJet u).word w := rfl

def pressureSobolevOperator :=
  mkLiftOp q ((gradientSpace κ m).subtypeL.comp $ pressureSolver (gradientSpace κ m) A.operator c hc
      $ coefficientOperator_coercive _ _ hpos)
    (·.solvePressure K κ m c hc hpos) (pressureConstant K c) (pressureConstant_nonneg K c hc)
    (·.solvePressure_norm_le ..)

@[simp]
theorem pressureSobolevOperator_value u :
    value (pressureSobolevOperator K κ m c hc hpos u) = A.pressure κ m c hc hpos (value u) := value_ofJet _

theorem pressureSobolevOperator_sumNorm (u : SobolevSpace q) :
    sumNorm (pressureSobolevOperator K κ m c hc hpos u) ≤ K.pressureConstant c * sumNorm u := by
  change sumNorm (ofJet $ solvePressure K κ m c hc hpos $ toJet u) ≤ _
  rw [sumNorm_ofJet, sumNorm_eq_jet u]
  exact solvePressure_norm_le ..

def projectedSourceOperator :=
  ContinuousLinearMap.id ℝ _ - (coefficientSobolevOperator K).comp (pressureSobolevOperator K κ m c hc hpos)

theorem sobolevValue_sub (a b : SobolevSpace q) : value (a - b) = value a - value b := rfl

@[simp]
theorem projectedSourceOperator_value u :
    value (projectedSourceOperator K κ m c hc hpos u) = value u - operator A (pressure A κ m c hc hpos $ value u) := by
  simp [projectedSourceOperator, sobolevValue_sub]

theorem projectedSource_gradient_zero u :
    gradientProjection κ m (value $ projectedSourceOperator K κ m c hc hpos u) = 0 := by
  simp [operator, pressure, liftedPressure_equation]

end

section
variable {s q n : ℕ} {A}
  (K : CoefficientJet standardDirection s A) (K0 : CoefficientJet standardDirection q A) (w) (h : n+q ≤ s) (u)

/-- The defect in commuting a derivative word with multiplication by a coefficient. -/
def coefficientCommutator : SobolevSpace q :=
  let W := wordAtLevel q n w h
  W (coefficientSobolevOperator K u) -
    coefficientSobolevOperator (restrict K q $ by omega) (W u)

theorem coefficientCommutator_norm :
    sumNorm (coefficientCommutator K w h u) =
      sobolevSize q
        ((multiply K $ toJet u).word w - operator A ((toJet u).word w)) := by
  simp [sumNorm_eq_size, coefficientCommutator, sobolevValue_sub, coefficientSobolevOperator_word, toJet_word u $ le_of_add_le_left h]

end

variable {α} [TopologicalSpace α] {q : ℕ} {A : α → SmoothCoefficient} {K : ∀ s, CoefficientJet standardDirection q $ A s} (κ m) {c} (hc : 0 < c) (hpos : ∀ s x v, c * norm v ^ 2 ≤ ⟪A s x v, v⟫) (t) (hM : ContinuousAt (fun s ↦ coefficientSobolevOperator $ K s) t)
include hM
theorem pressureSobolev_continuousAt :
    ContinuousAt (fun s ↦ pressureSobolevOperator (K s) κ m c hc $ hpos s) t := by
  set R := fun s ↦ pressureSobolevOperator _ κ m c hc $ hpos s
  set M := fun s ↦ coefficientSobolevOperator _
  let a := fun s ↦ 1 - (M t - M s) * R t
  have ha := ((hM.const_sub $ M t).mul_const $ R t).const_sub 1
  have hat : a t = 1 := by aesop
  apply (((NormedRing.inverse_continuousAt 1).comp_of_eq ha hat).const_mul _).congr_of_eventuallyEq
  filter_upwards [ha.eventually $ Units.isOpen.mem_nhds ⟨1, hat.symm⟩] with s hs
  change _ = R t * inverse (a s)
  rw [← show R s * a s = R t by
    ext1 u
    apply value_injective
    simp only [R, M, a, sobolevValue_sub, sub_apply, mul_apply_eq_comp, pressureSobolevOperator_value, coefficientSobolevOperator_value, operator, pressure]
    symm
    apply liftedPressure_unique
    apply prop
    simp [liftedPressure_equation], mul_inverse_cancel_right _ _ hs]

theorem projectedSource_continuousAt :
    ContinuousAt (fun s ↦ projectedSourceOperator (K s) κ m c hc $ hpos s) t :=
  (hM.clm_comp $ pressureSobolev_continuousAt (hM := hM) ..).const_sub _

end EulerSobolevCoefficientPressure
open EulerSobolevCoefficientPressure

namespace EulerH6Pressure

variable {s q n : ℕ} {A f}
  (K : CJet standardDirection s A) (J : SJet standardDirection s f)

def commutatorBlock q n :=
  ∑ w : Fin n → Fin 4, sobolevSize q ((multiply K J).word w - A.operator (J.word w))

theorem commutatorBlock_zero :
    commutatorBlock K J q 0 = 0 := by
  simp [commutatorBlock, show sobolevSize q 0 = 0 from (sumNorm_eq_size 0).symm.trans $ by simp [sumNorm]]

theorem commutatorBlock_bound_aux {g h} (a b : SobolevSpace q) (ha : value a = g) (hb : value b = h) :
    sobolevSize q (g + h) ≤ sobolevSize q g + sobolevSize q h := by
  subst ha hb
  refine le_of_eq_of_le (sumNorm_eq_size $ a + b).symm ?_
  simp [← sumNorm_eq_size, sumNorm, ← sum_add_distrib]
  exact sum_le_sum fun _ _ ↦ norm_add_le ..

theorem commutatorBlock_bound (h : n + q ≤ s) :
    commutatorBlock K J q n ≤ commutatorConvolution (coefficientBlock K q) (blockNorm J q) n := by
  induction n generalizing s f
  simp [commutatorConvolution_eq_sum, commutatorBlock_zero]
  rename_i n ih
  cases s
  omega
  rename_i r
  cases K
  cases J
  rename_i dA lowerA hA df lowerF hF
  let J := succ df lowerF hF
  rw [← one_mul $ commutatorConvolution .., ← commutator_step n (coefficientBlock_succ q) $ blockNorm_succ J q]
  refine le_trans ?_ $ sum_le_sum fun i _ ↦ add_le_add (le_of_le_of_eq (ih (succ dA lowerA hA).truncate (lowerF i) $ by omega) ?_) $ le_of_le_of_eq (multiply_blockNorm_bound (lowerA i) J.truncate (by omega : n + q ≤ _)) ?_
  rw [commutatorBlock, sum_word_snoc]
  gcongr
  rw [commutatorBlock, blockNorm_eq_word_sizes _ $ by omega, ← sum_add_distrib]
  gcongr
  rw [multiply, word_succ, word_succ, snoc_last, init_snoc, word_add, add_sub_right_comm]
  let W := wordAtLevel (s := r) q n w $ by omega
  exact commutatorBlock_bound_aux (W (ofJet _) - coefficientSobolevOperator (restrict (succ dA lowerA hA) q $ by omega) (W $ ofJet _)) (W $ ofJet _)
    (by simp [sobolevValue_sub, W]; rfl) $ (wordAtLevel_value ..).trans rfl
  all_goals simp (disch := simp_all; omega) [commutatorConvolution, leibnizConvolution, coefficientBlock, blockNorm, boundLevel_truncate, levelNorm_truncate]

end EulerH6Pressure

namespace EulerGradientReflection

theorem grad_refl_mem {κ m g} (hg : g ∈ gradientSpace κ m) :
    reflection g ∈ gradientSpace κ m := by
  refine topologicalClosure_mem_invtSubmodule (f := reflection.toContinuousLinearMap) (span_le.2 ?_) hg
  rintro f ⟨p, h, hf⟩
  have e x : localLift (fun y ↦ -p (-y)) x = fun y ↦ -localLift p (-x) ((-1 : ℝ) • y) := funext $ by simp [localLift, add_comm]
  exact subset_span ⟨fun y ↦ -p (-y), ⟨(h.1.comp_homeomorph $ .neg _).neg, fun x ↦ e x ▸ ((h.2 _).comp $ contDiff_const_smul _).neg⟩, by
    filter_upwards [reflection_ae f, measurePreserving_reflection.quasiMeasurePreserving.ae hf]
    simp only [liftedGradient, e, fderiv_fun_neg, fderiv_comp_smul]
    simp_all⟩

variable (A : SmoothCoefficient) (hA : ∀ x, A (-x) = A x)
include hA

theorem coefficientOperator_reflection  f : reflection (A.operator f) = A.operator (reflection f) := Lp.ext $ by
  filter_upwards [reflection_ae $ A.operator f, measurePreserving_reflection.quasiMeasurePreserving.ae $ A.operator_ae f,
    A.operator_ae $ reflection f, reflection_ae f]
  intros
  simp [*]

theorem pressure_reflection  κ m c hc hpos f :
    reflection (A.pressure κ m c hc hpos f) = A.pressure κ m c hc hpos (reflection f) := by
  have h f : gradientProjection κ m _ = reflection _ := eq_starProjection_of_mem_of_inner_eq_zero (grad_refl_mem $ starProjection_apply_mem _ f) fun w hw ↦ by
    rw [← reflection_involutive w, ← map_sub, reflection.inner_map_map]
    exact starProjection_inner_eq_zero f _ $ grad_refl_mem hw
  apply liftedPressure_unique
  exact grad_refl_mem $ prop _
  erw [← coefficientOperator_reflection A hA, h, liftedPressure_equation, ← h]
end EulerGradientReflection

namespace EulerSobolevReflection

open EulerGradientReflection ClosedSubmodule

/-- Reflection of a derivative array includes the sign of each derivative word. -/
def reflectionArrayOperator q :
    CLM (SobolevSpace q) (SobolevWord q → LiftL2) :=
  ContinuousLinearMap.pi fun w ↦ ((-1 : ℝ) ^ w.1.val) •
    (reflection.toContinuousLinearMap.comp $ wordOperator w)

/-- Joint pullback reflection as a genuine bounded map of the complete Sobolev space. -/
def sobolevReflection q : CLEnd (SobolevSpace q) :=
  (reflectionArrayOperator q).codRestrict (sobolevSubspace q).toSubmodule
    fun u ↦ mem_iInf.mpr fun e ↦ by
          show HasDerivAt _ ((-1 : ℝ) ^ _ • reflection _) 0
          convert! ((reflection).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 $ (word_hasDerivAt u (by omega) e.2.1 _).scomp_of_eq 0 (hasDerivAt_id 0).neg $ by simp).const_smul ((-1 : ℝ) ^ _) using 1
          exact funext fun t ↦ ((translation _).map_smul _ _).trans $ by
              simp [reflection_translation, translationPath, coveringMap, neg_smul]
              rfl
          simp [pow_succ]
          rfl

/-- The underlying field is the actual L² pullback by joint negation. -/
@[simp] theorem value_sobolevReflection u :
    value (sobolevReflection q u) = reflection (value u) :=
  one_smul ℝ _

/-- Truncating the Sobolev order commutes with actual reflection. -/
theorem truncate_reflection u :
    truncateOperator q (sobolevReflection (q + 1) u) =
      sobolevReflection q (truncateOperator q u) := rfl

/-- Every actual coordinate derivative reverses sign under joint reflection. -/
def oddReflection q :=
  -sobolevReflection q

/-- Odd reflection is represented by minus the field at the reflected point. -/
@[simp] theorem oddReflection_apply u :
    oddReflection q u = -sobolevReflection q u := rfl

end EulerSobolevReflection

-- Merged_MixedH5Product
open EulerSobolev EulerTransportDerivatives EulerVectorCylinder EulerRealCylinder EulerLpConvergence

variable {F} [NormedAddCommGroup F] [NormedSpace ℝ F] (q n : ℕ) (f : LiftDomain → F)
namespace EulerGeneralCylinderAlgebra

/-- Smoothness in the local coordinate lifts of a cylinder field. -/
abbrev CylinderSmooth :=
  ∀ x, ContDiff ℝ ∞ (localFieldLift f x)

/-- Every ordered coordinate derivative of the given order belongs to L². -/
abbrev CylinderWordL2 n :=
  ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative w f) 2 liftMeasure

def lowDerivativeConstant := 4 ^ q * 85 * cylinderEmbeddingConstant

def algebraConstant := (∑ n ∈ range (q + 1), (4 : ℝ) ^ n) * ((2 : ℝ) ^ q * lowDerivativeConstant q * 2)
theorem algebraConstant_nonneg : 0 ≤ algebraConstant q := by
  unfold algebraConstant lowDerivativeConstant
  positivity [cylinderEmbeddingConstant_nonneg]
end EulerGeneralCylinderAlgebra

open EulerGeneralCylinderAlgebra hiding lowDerivativeConstant

namespace EulerH6Nonlinear
open EulerCylinderAlgebra

section
theorem word_init_last {n}  w (f : LiftDomain → F) :
    iteratedFieldDerivative w f = iteratedFieldDerivative (init w) (fieldDerivative (standardDirection $ w $ last n) f) := by
  induction n
  rfl
  simp_all
  rfl

theorem word_zero {n} (w : Fin n → Fin 4) : iteratedFieldDerivative w (0 : LiftDomain → F) = 0 := by
  induction n
  all_goals ext
  all_goals simp_all [fieldDerivative]
  unfold localFieldLift
  simp

theorem word_sum' {α} [Fintype α] (f : α → LiftDomain → F) (hf : ∀ i, CylinderSmooth (f i)) {n} (w : Fin n → Fin 4) :
    iteratedFieldDerivative w (∑ i, f i) = ∑ i, iteratedFieldDerivative w (f i) := by
  induction n
  rfl
  simp [*]
  ext x
  rw [Finset.sum_apply, fieldDerivative, show localFieldLift (∑ i, _) x = ∑ i, localFieldLift (iteratedFieldDerivative (tail w) $ f i) x from funext $ by simp [localFieldLift],
    fderiv_sum fun i _ ↦ (iteratedFieldDerivative_smooth _ _ (hf i) x).differentiable nofun 0]
  simp [fieldDerivative]

variable {f : LiftDomain → ℝ} {g : LiftDomain → F} (hf : CylinderSmooth f) (hg : CylinderSmooth g)
include hf hg
theorem fd_smul a :
    fieldDerivative a (fun x ↦ f x • g x) = (fun x ↦ fieldDerivative a f x • g x) + (fun x ↦ f x • fieldDerivative a g x) := funext fun x ↦ by
  erw [fieldDerivative, fderiv_fun_smul ((hf x).differentiable nofun 0) $ (hg x).differentiable nofun 0]
  simp [fieldDerivative, localFieldLift, add_comm]

theorem word_smul_step {n} w :
    let a := standardDirection $ w $ last n
    iteratedFieldDerivative w (fun x ↦ f x • g x) =
      iteratedFieldDerivative (init w) (fun x ↦ fieldDerivative a f x • g x) +
      iteratedFieldDerivative (init w) fun x ↦ f x • fieldDerivative a g x := by
  rw [word_init_last, fd_smul hf hg]
  simpa using word_sum' ![_, _] (fun i ↦ by
      fin_cases i
      exact fun x ↦ (fieldDerivative_smooth _ f hf x).smul $ hg x
      exact fun x ↦ (hf x).smul $ fieldDerivative_smooth _ g hg x) _

end

def wordSobolevNorm := ∑ w : Fin n → Fin 4, liftSobolevNorm q (iteratedFieldDerivative w f)
theorem wordSobolevNorm_nonneg : 0 ≤ wordSobolevNorm q n f := by
    unfold wordSobolevNorm liftSobolevNorm
    positivity
@[simp] theorem wordSobolevNorm_zero : wordSobolevNorm q 0 f = liftSobolevNorm q f := sum_unique _

theorem wordSobolevNorm_succ :
    wordSobolevNorm q (n + 1) f = ∑ i, wordSobolevNorm q n (fieldDerivative (standardDirection i) f) := by
  simp only [wordSobolevNorm, sum_word_snoc, word_init_last, init_snoc, snoc_last]

def _root_.EulerBaseTransportCommutator.gradientFiveNorm :=
  ∑ i, liftSobolevNorm 5 (fieldDerivative (standardDirection i) f)

open EulerBaseTransportCommutator
abbrev Regular :=
  CylinderSmooth f ∧ ∀ j, CylinderWordL2 f j
theorem sum_derivative_sobolev_le :
    gradientFiveNorm f ≤ liftSobolevNorm 6 f := by
  rw [liftSobolevNorm, sum_range_succ']
  refine le_add_of_le_of_nonneg ?_ $ by positivity
  unfold gradientFiveNorm liftSobolevNorm
  rw [sum_comm]
  gcongr
  simp only [sum_word_snoc, word_init_last, init_snoc, snoc_last, le_refl]

variable {f}

theorem regular_word (hf : Regular f) {n} (w : Fin n → _) :
    Regular $ iteratedFieldDerivative w f :=
  ⟨iteratedFieldDerivative_smooth w f hf.1, fun _ v ↦ word_memLp le_rfl v w f fun r _ ↦ hf.2 r⟩

theorem wsn_sum_le {α} [Fintype α] (f : α → _ → F)
    (hf : ∀ i, Regular $ f i) :
    wordSobolevNorm q n (∑ i, f i) ≤ ∑ i, wordSobolevNorm q n (f i) := by
  unfold wordSobolevNorm
  rw [sum_comm]
  gcongr
  rw [word_sum' f fun i ↦ (hf i).1]
  unfold liftSobolevNorm
  rw [sum_comm]
  gcongr
  rw [sum_comm]
  gcongr with v
  rw [word_sum' _ fun i ↦ iteratedFieldDerivative_smooth w _ (hf i).1]
  simpa [sum_fn] using L2_sum_le
    fun i _ ↦ (regular_word (hf i) w).2 _ v

section
variable {q} (hq : 5 ≤ q) {d} {f : LiftDomain → ℝ} {g : LiftDomain → Domain d} (hf : CylinderSmooth f) (hg : CylinderSmooth g)
  (hfL2 : ∀ j ≤ q, CylinderWordL2 f j) (hgL2 : ∀ j ≤ q, CylinderWordL2 g j)
include hq hf hg hfL2 hgL2
theorem smul_words_bound {C} (hC : cylinderEmbeddingConstant * 85 ≤ C) (hd : d * cylinderEmbeddingConstant * 85 ≤ C)
    {n k l} (h : n + k + l ≤ q) (w : Fin n → Fin 4) (u : Fin k → Fin 4) (v : Fin l → Fin 4) :
    let p := iteratedFieldDerivative w fun x ↦ iteratedFieldDerivative u f x • iteratedFieldDerivative v g x
    MemLp p 2 liftMeasure ∧ (eLpNorm p 2 $ liftMeasure).toReal ≤
      2^n * C * liftSobolevNorm q f * liftSobolevNorm q g := by
  induction n generalizing k l
  rotate_left
  rename_i n ih
  let i := w $ last n
  obtain ⟨h1, h2⟩ := ih (by omega) (init w) (cons i u) v
  obtain ⟨h3, h4⟩ := ih (by omega) (init w) u $ cons i v
  rw [word_smul_step (iteratedFieldDerivative_smooth u f hf)
    $ iteratedFieldDerivative_smooth v g hg]
  use h1.add h3
  exact le_trans (eLpNorm_toReal_add_le _ h1 h3) $ le_of_le_of_eq (add_le_add h2 h4) $ by ring
  simp
  have := liftSobolevNorm_nonneg q f
  have := liftSobolevNorm_nonneg q g
  have := cylinderEmbeddingConstant_nonneg
  have := le_trans (by positivity) hC
  have hu := hfL2 k ?_ u
  have hv := hgL2 l ?_ v
  have hm := hu.1.smul hv.1
  by_cases hk : k + 3 ≤ q
  refine memLp_and_bound_of_ae_le_mul hm hv (by positivity)
    (word_L2_le_liftSobolevNorm (by omega) ..) $ .of_forall fun x ↦ ?_
  grw [norm_smul, real_cylinder_pointwise_le_H3 (iteratedFieldDerivative_smooth u f hf) fun j _ z ↦ word_memLp ?_ z u f hfL2, word_H3_le u f hk, ← mul_assoc, hC]
  omega
  rw [mul_right_comm]
  refine memLp_and_bound_of_ae_le_mul hm hu (by positivity)
    (word_L2_le_liftSobolevNorm (by omega) ..)
    $ .of_forall fun x ↦ ?_
  grw [norm_smul, mul_comm, vector_cylinder_pointwise_le_H3 _ _ (iteratedFieldDerivative_smooth v g hg) fun j _ z ↦ word_memLp ?_ z v g hgL2, word_H3_le v g ?_, ← mul_assoc, hd]
  all_goals omega

theorem cylinder_Hq_smul {C} (hC : cylinderEmbeddingConstant * 85 ≤ C) :
    liftSobolevNorm q (fun x ↦ f x • g x) ≤
      d * ((∑ n ∈ range (q + 1), 4 ^ n) * (2 ^ q * C * 2)) * liftSobolevNorm q f * liftSobolevNorm q g := by
  cases d
  simp [Subsingleton.elim (fun x ↦ f x • g x) 0, liftSobolevNorm, word_zero]
  rename_i d
  have := liftSobolevNorm_nonneg q f
  have := liftSobolevNorm_nonneg q g
  have := le_trans (by positivity [cylinderEmbeddingConstant_nonneg]) hC
  conv_lhs => unfold liftSobolevNorm
  refine le_trans (sum_le_sum fun n hn ↦ sum_le_sum fun w _ ↦ le_trans (smul_words_bound hq hf hg hfL2 hgL2 (C := (d + 1 : ℕ) * C) (le_trans hC $ le_mul_of_one_le_left this $ by simp) (by
      rw [mul_assoc]
      gcongr)
    (by grind) w elim0 elim0).2 (by
        gcongr
        norm_num
        grind : _ ≤ 2^q*(_*C)*_*_)) ?_
  simp [← sum_mul]
  rw [← sub_nonneg]
  ring_nf
  positivity

variable (d f g)
theorem _root_.EulerGeneralCylinderAlgebra.cylinder_Hq_scalar_vector_product :
    liftSobolevNorm q (fun x ↦ f x • g x) ≤ d * algebraConstant q * liftSobolevNorm q f * liftSobolevNorm q g :=
  cylinder_Hq_smul hq hf hg hfL2 hgL2 $ by
    unfold EulerGeneralCylinderAlgebra.lowDerivativeConstant
    rw [mul_comm, mul_assoc]
    exact le_mul_of_one_le_left (by positivity [cylinderEmbeddingConstant_nonneg]) $ one_le_pow₀ $ by norm_num
end

theorem regular_deriv (hf : Regular f) i :
    Regular $ fieldDerivative (standardDirection i) f :=
  regular_word hf ![i]

theorem regular_smul {f : LiftDomain → ℝ} {d} {g : _ → Domain d} (hf : Regular f) (hg : Regular g) :
    Regular fun x ↦ f x • g x :=
  ⟨fun x ↦ (hf.1 x).smul $ hg.1 x, fun j w ↦
    (smul_words_bound (q := j+5) le_add_self hf.1 hg.1
      (fun n _ ↦ hf.2 n) (fun n _ ↦ hg.2 n) (le_max_left _ _) (le_max_right _ _) (by omega)
      w elim0 elim0).1⟩

theorem regular_coordinate {b}
    (hb : Regular b) i : Regular $ coordinate 4 i ∘ b :=
  ⟨postcomp_smooth _ b hb.1, fun _ ↦
    postcomp_word_memLp le_rfl _ b hb.1 fun j _ ↦ hb.2 j⟩

def productConstant (q : ℕ) := (q : ℝ) * (5461 * 128 * lowDerivativeConstant)
theorem productConstant_nonneg  q : 0 ≤ productConstant q := by
    unfold productConstant lowDerivativeConstant
    positivity [cylinderEmbeddingConstant_nonneg]

theorem wordSobolevNorm_postcomp_le {F G} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    q n {L : CLM F G} (hL : norm L ≤ 1) f (hf : CylinderSmooth f)
    (hfL2 : ∀ j, CylinderWordL2 f j) :
    wordSobolevNorm q n (L ∘ f) ≤ wordSobolevNorm q n f :=
  sum_le_sum fun w _ ↦
    have h := regular_word ⟨hf, hfL2⟩ w
    iteratedFieldDerivative_postcomp L w f hf ▸ postcomp_sobolevNorm_le q L hL _ h.1 fun j _ ↦ h.2 j

def transportField q (b : LiftDomain → Domain 4) (e : LiftDomain → Domain q) : LiftDomain → Domain q :=
  ∑ i, fun x ↦ b x i • fieldDerivative (standardDirection i) e x

section
variable {q n} {s C} (h0 : ∀ {f : _ → ℝ} {g : _ → Domain q}, Regular f → Regular g → liftSobolevNorm s (fun x ↦ f x • g x) ≤ C * liftSobolevNorm s f * liftSobolevNorm s g)
include h0
theorem prod_wsn {f : _ → ℝ} {g : _ → Domain q} (hf : Regular f) (hg : Regular g) :
    wordSobolevNorm s n (fun x ↦ f x • g x) ≤ C * leibnizConvolution (wordSobolevNorm s · f) (wordSobolevNorm s · g) n := by
  induction n generalizing f g
  simpa [leibnizConvolution, mul_assoc] using h0 hf hg
  rename_i n ih
  rw [wordSobolevNorm_succ, ← product_step n (wordSobolevNorm_succ s · f) (wordSobolevNorm_succ s · g)]
  gcongr
  grw [← ih (regular_deriv hf i) hg, ← ih hf $ regular_deriv hg i]
  simpa [add_comm, fd_smul hf.1 hg.1] using wsn_sum_le s n ![_, _] $ forall_fin_two.2 ⟨regular_smul (regular_deriv hf i) hg, regular_smul hf $ regular_deriv hg i⟩

theorem trans_wsn (hC : 0 ≤ C) {b e} (hb : Regular b) (he : Regular e) :
    wordSobolevNorm s n (transportField q b e) ≤ C * leibnizConvolution (wordSobolevNorm s · b) (fun l ↦ wordSobolevNorm s (l + 1) e) n := by
  refine le_trans (wsn_sum_le s n _ fun i ↦ regular_smul (regular_coordinate hb i) $ regular_deriv he i)
    $ le_trans (sum_le_sum fun i _ ↦ prod_wsn h0 (regular_coordinate hb i) $ regular_deriv he i) ?_
  simp [leibnizConvolution, ← mul_sum, wordSobolevNorm_succ]
  rw [sum_comm]
  gcongr
  rw [mul_sum]
  gcongr
  apply wordSobolevNorm_nonneg
  exact wordSobolevNorm_postcomp_le s _ (coordinate_norm_le 4 _) b hb.1 hb.2
end

theorem product_wordSobolevNorm_bound q n {f : LiftDomain → ℝ} (g : LiftDomain → Domain q)
    (hf : CylinderSmooth f) (hg : CylinderSmooth g)
    (hfL2 : ∀ j, CylinderWordL2 f j)
    (hgL2 : ∀ j, CylinderWordL2 g j) :
    wordSobolevNorm 6 n (fun x ↦ f x • g x) ≤ productConstant q * leibnizConvolution (wordSobolevNorm 6 · f) (wordSobolevNorm 6 · g) n :=
  prod_wsn (fun hf hg ↦ le_of_le_of_eq (cylinder_Hq_smul (by norm_num) hf.1 hg.1 (fun j _ ↦ hf.2 j) (fun j _ ↦ hg.2 j) (C := lowDerivativeConstant)
    $ by grind [lowDerivativeConstant, cylinderEmbeddingConstant_nonneg])
    $ by
        simp only [sum_range_succ, sum_range_zero, productConstant]
        ring) ⟨hf,hfL2⟩ ⟨hg,hgL2⟩

theorem transport_shifted_weighted_bound q N ρ (hrho : 0 < ρ)  b  e
    (hb : CylinderSmooth b) (he : CylinderSmooth e)
    (hbL2 : ∀ j, CylinderWordL2 b j)
    (heL2 : ∀ j, CylinderWordL2 e j) :
    (∑ n ∈ range N, (n + 1 : ℕ) * weight ρ (n + 1) * wordSobolevNorm 6 n (transportField q b e)) ≤
      2 * productConstant q * (∑ l ∈ range (N + 1), weight ρ l * wordSobolevNorm 6 l b) *
        (∑ j ∈ range (N + 1), j * weight ρ j * wordSobolevNorm 6 j e) := by
  have := productConstant_nonneg q
  refine le_trans (sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (trans_wsn (fun hf hg ↦ by simpa [leibnizConvolution, mul_assoc] using product_wordSobolevNorm_bound q 0 _ hf.1 hg.1 hf.2 hg.2) this ⟨hb,hbL2⟩ ⟨he,heL2⟩)
    $ by
        unfold weight
        positivity) ?_
  simp only [mul_left_comm, ← mul_sum, leibnizConvolution]
  grw [wprod_le (fun j ↦ by
      unfold weight
      positivity) N (wordSobolevNorm_nonneg 6 · b) (fun x ↦ wordSobolevNorm_nonneg 6 (x+1) e) (weight_pos hrho · |>.le) fun j l _ ↦ shifted_term hrho j l,
    sum_range_succ, sum_range_succ']
  rw [← sub_nonneg]
  ring_nf
  unfold weight wordSobolevNorm liftSobolevNorm
  positivity

def lowerProductConstant (d : ℕ) := (d : ℝ) * algebraConstant 5
theorem lowerProductConstant_nonneg d : 0 ≤ lowerProductConstant d := mul_nonneg d.cast_nonneg $ algebraConstant_nonneg 5

theorem transport_lower_weighted_bound N ρ (hr : 0 < ρ)
    b (e : LiftDomain → Vector3)
    (hb : LiftSmooth b)
    (he : LiftSmooth e)
    (hbL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative w b) 2 $ liftMeasure)
    (heL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative w e) 2 $ liftMeasure) :
    (∑ n ∈ range (N+1), weight ρ n*wordSobolevNorm 5 n (transportField 3 b e)) ≤
      5460*lowerProductConstant 3*
        (∑ l ∈ range (N+1), weight ρ l*wordSobolevNorm 6 l b)*
        (∑ j ∈ range (N+1), weight ρ j*wordSobolevNorm 6 j e) := by
  have := lowerProductConstant_nonneg 3
  rw [mul_assoc]
  grw [← unshifted_product_sum ρ hr N (wordSobolevNorm_nonneg 6 · b) (wordSobolevNorm_nonneg 6 · e)]
  simp_rw [mul_sum, mul_left_comm]
  unfold weight
  gcongr
  grw [trans_wsn (fun hf hg ↦ by
      simpa [lowerProductConstant] using cylinder_Hq_scalar_vector_product
        le_rfl 3 _ _ hf.1 hg.1 (fun j _ ↦ hf.2 j) fun j _ ↦ hg.2 j) this
    ⟨hb,hbL⟩ ⟨he,heL⟩]
  rw [mul_assoc]
  refine le_trans ?_ $ le_mul_of_one_le_left ?_ $ by norm_num
  all_goals unfold leibnizConvolution wordSobolevNorm liftSobolevNorm; beta_reduce
  gcongr
  norm_num
  rw [← (consEquiv _).sum_comp, sum_prod_type, sum_comm]
  gcongr with w
  exact sum_derivative_sobolev_le $ iteratedFieldDerivative w e
  positivity
end EulerH6Nonlinear

namespace EulerMixedH5Product
def mixedConstant := 3 * 85 * cylinderEmbeddingConstant
theorem mixedConstant_nonneg : 0 ≤ mixedConstant := by grind [mixedConstant, cylinderEmbeddingConstant_nonneg]
end EulerMixedH5Product
open EulerH6Nonlinear EulerMixedH5Product

namespace EulerBaseTransportCommutator

def scalarCommutator {n} (w : Fin n → Fin 4) (f : LiftDomain → ℝ) (g : LiftDomain → Vector3) :=
  iteratedFieldDerivative w (fun x ↦ f x • g x) - fun x ↦ f x • iteratedFieldDerivative w g x

theorem scalarCommutator_bound {n} (hn : n ≤ 6) (w : Fin n → Fin 4)  f   g    (hf : CylinderSmooth f) (hg : CylinderSmooth g)
    (hfL : ∀ j ≤ 6, CylinderWordL2 f j)
    (hgL : ∀ j ≤ 5, CylinderWordL2 g j) :
    MemLp (scalarCommutator w f g) 2 liftMeasure ∧
      (eLpNorm (scalarCommutator w f g) 2 $ liftMeasure).toReal ≤ (2 ^ n - 1) * mixedConstant * gradientFiveNorm f * liftSobolevNorm 5 g := by
  have hmain {m l} (h : m + l ≤ 6) (a : Fin m → _) (v : Fin l → _) :
      let p := scalarCommutator a f $ iteratedFieldDerivative v g
      MemLp p 2 liftMeasure ∧ (eLpNorm p 2 liftMeasure).toReal ≤ (2 ^ m - 1) * mixedConstant * gradientFiveNorm f * liftSobolevNorm 5 g := by
    induction m generalizing l
    simp [scalarCommutator]
    rename_i m ih
    let i := a $ last m
    rw [scalarCommutator, word_smul_step hf $ iteratedFieldDerivative_smooth v g hg, word_init_last, add_sub_assoc]
    have := mixedConstant_nonneg
    have h1 := smul_words_bound le_rfl
      (fieldDerivative_smooth _ f hf) hg
      (fun j hj z ↦ word_memLp ?_ z ![i] f hfL) hgL (C := mixedConstant) ?_ ?_
      ?_ (init a) elim0 v
    have h2 := ih ?_ (init a) $ cons i v
    have := liftSobolevNorm_nonneg 5 g
    use h1.1.add h2.1
    refine (eLpNorm_toReal_add_le _ h1.1 h2.1).trans ?_
    grw [h1.2, h2.2, show _ ≤ gradientFiveNorm f from single_le_sum (fun _ _ ↦ liftSobolevNorm_nonneg ..) $ mem_univ _]
    ring_nf
    rfl
    all_goals grind [mixedConstant]
  exact hmain hn w elim0
end EulerBaseTransportCommutator

namespace EulerExternalTransportCommutator
open EulerBaseTransportCommutator

variable {n} (w : Fin n → Fin 4) (b : LiftDomain → Domain 4) (e : LiftDomain → Vector3)
def transportCommutator : LiftDomain → Vector3 :=
  iteratedFieldDerivative w (transportField 3 b e) - transportField 3 b (iteratedFieldDerivative w e)

theorem transportCommutator_eq_sum (hb : CylinderSmooth b) (he : CylinderSmooth e) :
    transportCommutator w b e = ∑ i, scalarCommutator w (coordinate 4 i ∘ b) (fieldDerivative (standardDirection i) e) := by
  unfold transportCommutator transportField
  rw [word_sum' .., ← sum_sub_distrib]
  have hc {m} (v : Fin m → _) a : iteratedFieldDerivative v (fieldDerivative a e) = fieldDerivative a (iteratedFieldDerivative v e) := by
    induction m
    rfl
    simp [*]
    exact funext $ fieldDerivatives_commute _ _ _ $ iteratedFieldDerivative_smooth _ e he
  simp_rw [scalarCommutator, hc]
  rfl
  exact fun i x ↦ (postcomp_smooth (coordinate 4 i) b hb x).smul $ fieldDerivative_smooth _ e he x

def transportCommutatorNorm n b e :=
  ∑ w : Fin n → Fin 4, liftSobolevNorm 6 (transportCommutator w b e)

theorem transportCommutator_weighted_bound N ρ (hrho : 0 < ρ) b  e
    (hb : CylinderSmooth b) (he : CylinderSmooth e)
    (hbL : ∀ j, CylinderWordL2 b j)
    (heL : ∀ j, CylinderWordL2 e j) :
    (∑ n ∈ range (N + 1), weight ρ n * transportCommutatorNorm n b e) ≤
      productConstant 3 * ρ⁻¹ * (∑ l ∈ range (N + 1), weight ρ l * wordSobolevNorm 6 l b) *
        (∑ j ∈ range (N + 1), j * weight ρ j * wordSobolevNorm 6 j e) := by
  have := productConstant_nonneg 3
  have hsr {n} (w : Fin n → _) {f g} hf hg : Regular $ scalarCommutator w f g :=
    let ⟨h1, h2⟩ := regular_word (regular_smul hf hg) w
    let ⟨h3, h4⟩ := regular_smul hf $ regular_word hg w
    ⟨fun x ↦ (h1 x).sub $ h3 x, fun j v ↦ word_sub v h1 h3 ▸ (h2 j v).sub (h4 j v)⟩
  have hch6 {f g} (hf : Regular f) (hg : Regular g) n :
      (∑ w : Fin n → _, liftSobolevNorm 6 (scalarCommutator w f g)) ≤
        productConstant 3 * commutatorConvolution (wordSobolevNorm 6 · f) (wordSobolevNorm 6 · g) n := by
    induction n generalizing g
    simp [scalarCommutator, liftSobolevNorm, EulerH6Nonlinear.word_zero, commutatorConvolution_eq_sum]
    rename_i n ih
    rw [sum_word_snoc, ← commutator_step n (wordSobolevNorm_succ 6 · f) (wordSobolevNorm_succ 6 · g)]
    gcongr
    have hdf := regular_deriv hf i
    grw [← ih $ regular_deriv hg i, ← product_wordSobolevNorm_bound 3 n _ hdf.1 hg.1 hdf.2 hg.2]
    rw [wordSobolevNorm, ← sum_add_distrib]
    gcongr
    rw [scalarCommutator, word_smul_step hf.1 hg.1, word_init_last, add_sub_assoc]
    simpa [add_comm, scalarCommutator] using wsn_sum_le 6 0 ![_, _] $ forall_fin_two.2 ⟨regular_word (regular_smul hdf hg) w, hsr w hf $ regular_deriv hg i⟩
  have key n : transportCommutatorNorm n b e ≤ productConstant 3 * commutatorConvolution (wordSobolevNorm 6 · b) (wordSobolevNorm 6 ·.succ e) n := by
    have hbi := regular_coordinate ⟨hb,hbL⟩
    have hdi := regular_deriv ⟨he,heL⟩
    refine le_trans ?_ $ le_trans (sum_le_sum (s := .univ) fun i _ ↦ hch6 (hbi i) (hdi i) n) ?_
    rw [transportCommutatorNorm, sum_comm]
    gcongr
    simpa [transportCommutator_eq_sum _ b e hb he] using wsn_sum_le 6 0 _ fun i ↦ hsr w (hbi i) $ hdi i
    simp [commutatorConvolution_eq_sum, wordSobolevNorm_succ 6 _ e, mul_sum]
    rw [sum_comm]
    gcongr
    apply wordSobolevNorm_nonneg
    exact wordSobolevNorm_postcomp_le 6 _ (coordinate_norm_le 4 _) b hb hbL
  grw [key]
  simp [mul_left_comm $ weight ρ _, ← mul_sum]
  grw [cprod_le hrho (fun j ↦ by
      unfold weight
      positivity) N (wordSobolevNorm_nonneg 6 · b) (fun _ ↦ wordSobolevNorm_nonneg ..)
    $ ext_term hrho, sum_range_succ',
    sum_range_succ']
  simp [mul_assoc, ← mul_sum]
  rw [← sub_nonneg]
  ring_nf
  unfold weight wordSobolevNorm liftSobolevNorm
  positivity
  unfold weight
  positivity
end EulerExternalTransportCommutator

-- Merged_UnshiftedProducts

/-! Actual unshifted Gevrey product and lower-pressure estimates with constants independent of truncation. -/

/-- The positive coefficient sum is a geometric tail, uniformly in its cutoff. -/
theorem EulerPressureCommutatorWeights.positiveCoefficientSum_bound ρ Rc (hr : 0 < ρ) (hRc : 0 ≤ Rc)
    (hsmall : ρ*Rc ≤ 1/2)  N (A : ℕ → ℝ)
    (hA : ∀ l, 1 ≤ l → l ≤ N → A l ≤ Rc^l * l !^2) :
    (∑ l ∈ range N, weight ρ (l+1) * A (l+1)) ≤ 2*(ρ*Rc) := by
  have h n : ∑ k ∈ range n, (ρ*Rc) ^ (k + 1) ≤ 2 * (ρ*Rc) := by
    induction n
    all_goals simp_all [sum_range_succ', pow_succ' _ $ _ + 1, ← mul_sum]
    nlinarith [mul_nonneg hr.le hRc]
  grw [← h N]
  gcongr with l
  unfold weight
  grw [hA _ l.succ_pos $ by grind, mul_pow]
  field_simp
  rfl

namespace EulerH6Pressure

open EulerPressureCommutatorWeights

/-- The actual fixed-Sobolev external coefficient commutator has a bound using only the shifted pressure below the cutoff. -/
theorem commutatorBlock_weighted_shifted {s q A p}
    (K : CoefficientJet standardDirection s A)
    (P : SpatialJet standardDirection s p)
     N (hN : N+q ≤ s) ρ Rc (hr : 0 < ρ) (hRc : 0 ≤ Rc) (hsmall : ρ*Rc ≤ 1/2)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock K q l ≤ Rc^l*l !^2) :
    (∑ n ∈ range (N+1), weight ρ n * commutatorBlock K P q n) ≤
      2*Rc * ∑ j ∈ range N, (j+1 : ℕ)*weight ρ (j+1)*blockNorm P q j := by
  refine le_trans (sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (commutatorBlock_bound K P $ by grind) $ by
        unfold weight
        positivity) $
    le_trans (cprod_le hr (fun j ↦ by
        unfold weight
        positivity) N
      (fun _ ↦ coefficientBlock_nonneg K) (fun _ ↦ blockNorm_nonneg P) $ ext_term hr) ?_
  simp [mul_assoc, ← mul_sum]
  grw [positiveCoefficientSum_bound ρ Rc hr hRc hsmall N _ hcoeff]
  field_simp
  rfl
  simp [weight, blockNorm, levelNorm_eq_words]
  positivity

open SmoothCoefficient in
/-- A differentiated pressure solves the same projected equation with the commutator subtracted. -/
theorem pressure_word_inverse {s q n A} (K : CJet standardDirection s A) (u : SobolevSpace s)
    κ m c hc hpos (w : Fin n → Fin 4) (h : n+q ≤ s) :
    let W := wordAtLevel q n w h
    let p := pressureSobolevOperator K κ m c hc hpos u
    W p = pressureSobolevOperator (restrict K q $ by omega) κ m c hc hpos (W u - coefficientCommutator K w h p) := by
  intro W p
  let Q := liftOperator s (gradientProjection κ m) $ by simp [gradientProjection_translation]
  have hQ (x : SobolevSpace s) hn : gradientProjection κ m (word x hn w) = word (Q x) hn w := rfl
  have hg : Q p = p := value_injective $ starProjection_eq_self_iff.2
    (show value p ∈ gradientSpace κ m from pressureSobolevOperator_value .. ▸ prop _)
  have he : Q (coefficientSobolevOperator K p) = Q u := value_injective $ by
    change gradientProjection κ m (value $ coefficientSobolevOperator K p) = gradientProjection κ m (value u)
    simp [p, operator, pressure, liftedPressure_equation]
  apply value_injective
  rw [pressureSobolevOperator_value]
  apply liftedPressure_unique
  · exact starProjection_eq_self_iff.1 $ congrArg (value ∘ W) hg
  · simp [W, coefficientCommutator, sobolevValue_sub, hQ, he, operator]

variable {s q : ℕ} {A} (K : CoefficientJet standardDirection s A) (u : SobolevSpace s) (κ : ℝ) (m : Vector3) (c) (hc : 0 < c)
  (hpos : ∀ x v, c * norm v ^ 2 ≤ ⟪A x v, v⟫) (N) (hN : N + q ≤ s) (ρ Rc M) (hr : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
  (hbase : (restrict K q $ by omega).pressureConstant c ≤ M) (hsmall : 4 * M * (ρ * Rc) ≤ 1)
  (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock K q l ≤ Rc ^ l * (l ! : ℝ) ^ 2)
include hN hr hRc hM hbase hsmall hcoeff

theorem pressure_core {v : ℕ → ℝ} (hv : 0 ≤ v)
    (hw : ∀ j l, v (j+l) * (j+l).choose l ≤ weight ρ l * v j) :
    let p := pressureSobolevOperator K κ m c hc hpos u
    (∑ n ∈ range (N+1), v n * blockNorm (toJet p) q n) ≤
      2*M * ∑ n ∈ range (N+1), v n * blockNorm (toJet u) q n := by
  intro p
  let b := blockNorm (toJet p) q
  have hn n : 0 ≤ v n * b n := mul_nonneg (hv n) $ blockNorm_nonneg _
  have hs := sum_le_sum (s := range $ N+1) fun n hm ↦
    mul_le_mul_of_nonneg_left (?_ : b n ≤ M * (blockNorm (toJet u) q n + commutatorConvolution (coefficientBlock K q) b n)) $ hv n
  have hc := le_trans (cprod_le hr hv N (A := coefficientBlock K q) (fun _ ↦ coefficientBlock_nonneg K) (fun _ ↦ blockNorm_nonneg _)
    (hw · $ · + 1)) $ mul_le_mul
      (positiveCoefficientSum_bound ρ Rc hr hRc (by nlinarith) N _ hcoeff)
      (sum_le_sum_of_subset_of_nonneg (range_mono N.le_succ) fun n _ _ ↦ hn n)
      (sum_nonneg' hn) $ by positivity
  simp [mul_add, sum_add_distrib, mul_left_comm, ← mul_sum] at hs
  nlinarith [sum_nonneg fun n (_ : n ∈ range (N+1)) ↦ hn n]
  have h : n+q ≤ s := by grind
  grw [← commutatorBlock_bound _ _ h]
  simp [b, blockNorm_wordSum _ h, commutatorBlock, ← sum_add_distrib, mul_sum]
  gcongr
  rw [← coefficientCommutator_norm K _ h, pressure_word_inverse K u κ m c hc hpos w h]
  exact le_trans (pressureSobolevOperator_sumNorm ..) $ mul_le_mul hbase
    (by simp only [sumNorm, ← sum_add_distrib]
        exact sum_le_sum fun _ _ ↦ norm_sub_le ..)
    (by simp [sumNorm]; positivity) (le_trans zero_le_one hM)

theorem pressure_unshifted_Hq_bound :
    (∑ n ∈ range (N+1), weight ρ n *
      blockNorm (toJet $ pressureSobolevOperator K κ m c hc hpos u) q n) ≤
      2*M * ∑ n ∈ range (N+1), weight ρ n * blockNorm (toJet u) q n := by
  apply pressure_core <;> first | assumption | exact unshifted_product_term hr | intro
  unfold weight
  positivity

theorem pressure_shifted_Hq_bound :
    (∑ n ∈ range (N+1), (n+1 : ℕ)*weight ρ (n+1) *
      blockNorm (toJet $ pressureSobolevOperator K κ m c hc hpos u) q n) ≤
      2*M * ∑ n ∈ range (N+1), (n+1 : ℕ)*weight ρ (n+1) * blockNorm (toJet u) q n := by
  apply pressure_core <;> first | assumption | exact shifted_term hr | intro
  unfold weight
  positivity

end EulerH6Pressure
