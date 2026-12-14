import PDE.FourierElliptic.GevreyOperators

/-!
# Parameter-dependent Sobolev blocks

Sobolev block norms for parameter-dependent fields, their algebraic operations, acceleration and
scaling, polynomial cost majorants, and time-Lp coefficient and Gram-inverse maps.
-/

open scoped RealInnerProductSpace
open ContDiff ContinuousLinearMap EulerCoerciveProjection EulerJetProductBounds EulerTimeH1OperatorProduct EulerTimeLp Finset Nat Polynomial Real

variable {E F G P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
noncomputable section
open EulerGevrey
open EulerOperatorGevreyCalculus

-- Merged_ParameterSobolevBlocks
namespace EulerParameterWordGevrey
open ContinuousMultilinearMap Fin Fintype EulerH6Pressure EulerSobolevConvolution EulerHilbertCoerciveGevrey
section
variable (directions : ι → P) (f : P → E)
def wordDerivative {n} (w : Fin n → ι) (x : P) :=
  iteratedFDeriv ℝ n f x fun j ↦ directions $ w j

def wordSum (n : ℕ) (x : P) :=
  ∑ w : Fin n → ι, ‖wordDerivative directions f w x‖

variable {f} in
omit [Fintype ι] in
theorem wordDerivative_contDiff (hf : ContDiff ℝ ∞ f) {n} (w : Fin n → ι) :
    ContDiff ℝ ∞ (wordDerivative directions f w) :=
  comp (apply ℝ _ E _).contDiff
    $ iteratedFDeriv_right hf le_rfl
end
section
variable {ι : Type*} (directions : ι → P)
variable {directions} in
theorem wordDerivative_comp_clm (L : CLM E F)
    {f} (hf : ContDiff ℝ ∞ f) {n} (w : Fin n → ι) x :
    wordDerivative directions (L ∘ f) w x = L (wordDerivative directions f w x) := by
  simp [wordDerivative, iteratedFDeriv_comp_left L hf.contDiffAt natCastLeInftyPS]

/-- Word derivatives of an orbit of an additive action of continuous linear maps are translated by the action. -/
theorem orbit_wordDerivative {𝓕} [FunLike 𝓕 E E] [ContinuousLinearMapClass 𝓕 ℝ E E] {T : P → 𝓕}
    (hT : ∀ a b x, T a (T b x) = T (a+b) x) {u} (hu : ContDiff ℝ ∞ (T · u)) {n} (w : Fin n → ι) a :
    T a (wordDerivative directions (T · u) w 0) = wordDerivative directions (T · u) w a :=
  (wordDerivative_comp_clm (.mk (T a) : CLEnd E) hu w 0).symm.trans $
    (congrArg (wordDerivative directions · w 0) $ funext (hT a · u)).trans $ by simp [wordDerivative, iteratedFDeriv_comp_add_left (f := (T · u))]
variable (f : P → E)
def directional (i : ι) :=
  fun x ↦ fderiv ℝ f x $ directions i

variable {f} in
theorem directional_contDiff (hf : ContDiff ℝ ∞ f) i :
    ContDiff ℝ ∞ (directional directions f i) := by
  unfold directional
  fun_prop

theorem wordDerivative_zero {w : Fin 0 → ι} x : wordDerivative directions f w x = f x :=
  iteratedFDeriv_zero_apply _

theorem wordDerivative_add {g : P → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {n} (w : Fin n → ι) x :
    wordDerivative directions (f+g) w x =
      wordDerivative directions f w x+wordDerivative directions g w x := by
  simp [wordDerivative, iteratedFDeriv_add (of_le hf natCastLeInftyPS) $ of_le hg natCastLeInftyPS]

theorem wordDerivative_snoc (hf : ContDiff ℝ ∞ f)
    {n} (w : Fin n → ι) i x :
    wordDerivative directions f (snoc w i) x =
      wordDerivative directions (directional directions f i) w x := by
  simp [wordDerivative, iteratedFDeriv_succ_apply_right, init_def]
  exact (wordDerivative_comp_clm (.apply ℝ E _) (fderiv_right hf le_rfl) w x).symm

theorem directional_clm_apply {A : P → CLM E F}
    {f} (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)  i :
    directional directions (fun x ↦ A x $ f x) i =
      (fun x ↦ A x $ directional directions f i x) +
      (fun x ↦ directional directions A i x $ f x) := by
  ext
  simp [directional, fderiv_clm_apply (differentiable hA _ _) $ differentiable hf _ _]

variable [Fintype ι] (directions : ι → P)
theorem sum_words_snoc n (a : (_ → ι) → ℝ) :
    univ.sum a = ∑ i, ∑ w : Fin n → ι, a (snoc w i) := by
  rw [← (snocEquiv _).sum_comp, sum_prod_type]
  rfl

variable (f : P → E)
theorem wordSum_zero x :
    wordSum directions f 0 x = ‖f x‖ := by
  simp [wordSum, wordDerivative_zero]

theorem wordSum_nonneg n x :
    0 ≤ wordSum directions f n x := by
  unfold wordSum
  positivity

theorem wordSum_succ (hf : ContDiff ℝ ∞ f) n x :
    wordSum directions f (n+1) x = ∑ i, wordSum directions (directional directions f i) n x := by
  simp [wordSum, sum_words_snoc, wordDerivative_snoc directions f hf]

theorem wordSum_add_le {f g : P → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {n x} :
    wordSum directions (f+g) n x ≤ wordSum directions f n x+wordSum directions g n x := by
  simp (disch := fun_prop) [wordSum, ← sum_add_distrib, wordDerivative_add]
  gcongr
  apply norm_add_le

end
attribute [local fun_prop] wordDerivative_contDiff directional_contDiff
theorem wordSum_bilinear_le {P E F G ι} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι] (directions : ι → P) (B : CLM E $ CLM F G) f g (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) n x :
    wordSum directions (fun y ↦ B (f y) $ g y) n x ≤
      norm B*leibnizConvolution (wordSum directions f · x)
        (wordSum directions g · x) n := by
  induction n generalizing f g
  simp [wordSum_zero, leibnizConvolution, ← mul_assoc, le_opNorm₂]
  rename_i n ih
  rw [wordSum_succ directions _ $ by fun_prop, ← product_step n
    (wordSum_succ directions f hf · x) (wordSum_succ directions g hg · x)]
  gcongr
  grw [directional_clm_apply directions (by fun_prop) hg, show directional directions _ i = (B $ directional directions f i ·) by
    rw [directional_clm_apply directions contDiff_const hf]
    ext
    simp [directional], wordSum_add_le directions (by fun_prop) $ by fun_prop, ih f _ hf $ by fun_prop, ih _ g (by fun_prop) hg]

section
variable (directions : ι → P) (q : ℕ)
section
variable (f : P → E)
def baseSize (x : P) :=
  ∑ k ∈ range (q+1), wordSum directions f k x

section
variable (n : ℕ) (x : P)
def block :=
  ∑ w : Fin n → ι, baseSize directions q (wordDerivative directions f w) x

def coefficientBlock :=
  2^q*block directions q f n x

end
theorem baseSize_nonneg x :
    0 ≤ baseSize directions q f x := by
  unfold baseSize wordSum
  positivity

theorem block_nonneg n x :
    0 ≤ block directions q f n x := by
  unfold block baseSize wordSum
  positivity

theorem coefficientBlock_nonneg n x :
    0 ≤ coefficientBlock directions q f n x := by
  unfold coefficientBlock block baseSize wordSum
  positivity

theorem baseSize_mono x {p q} (hpq : p ≤ q) :
    baseSize directions p f x ≤ baseSize directions q f x := by
  unfold baseSize wordSum
  gcongr

theorem norm_le_baseSize x :
    ‖f x‖ ≤ baseSize directions q f x := by
  simpa [baseSize, wordSum_zero] using baseSize_mono directions f x q.zero_le

theorem block_zero x :
    block directions q f 0 x = baseSize directions q f x := by
  simp [block, funext $ wordDerivative_zero directions f]

section
variable (hf : ContDiff ℝ ∞ f)
include hf
variable {directions q f} in
theorem baseSize_succ x :
    baseSize directions (q+1) f x = ‖f x‖+∑ i, baseSize directions q (directional directions f i) x := by
  rw [baseSize, sum_range_succ']
  simp [wordSum_zero, wordSum_succ directions f hf, add_comm]
  exact sum_comm

theorem sum_wordSum_wordDerivative k n x :
    (∑ w : Fin k → ι, wordSum directions (wordDerivative directions f w) n x) =
      wordSum directions f (k+n) x := by
  induction k generalizing f
  simp [funext $ wordDerivative_zero directions f]
  rename_i k ih
  simp_rw [sum_words_snoc, funext $ wordDerivative_snoc directions f hf _ _, ih _ $ directional_contDiff directions hf _, add_right_comm, wordSum_succ directions f hf]

variable {directions q f} in
/-- The actual fixed-base block is the finite sum of the higher word levels. -/
theorem block_eq_sum_levels n x :
    block directions q f n x = ∑ k ∈ range (q+1), wordSum directions f (n+k) x := by
  simp [block, baseSize, ← sum_wordSum_wordDerivative directions f hf]
  exact sum_comm
theorem block_succ n x :
    block directions q f (n+1) x = ∑ i, block directions q (directional directions f i) n x := by
  simp [block, sum_words_snoc, funext $ wordDerivative_snoc directions f hf _ _]
end

variable (g : P → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
include hf hg
variable {directions q f g} in
theorem block_add_le n x :
    block directions q (f+g) n x ≤ block directions q f n x+block directions q g n x := by
  simp [block_eq_sum_levels (f := f+g) $ add hf hg, block_eq_sum_levels, hf, hg, ← sum_add_distrib]
  gcongr
  apply wordSum_add_le directions hf hg

variable {directions q f g} in
theorem block_sub_le n x :
    block directions q (f-g) n x ≤ block directions q f n x+block directions q g n x := by
  simpa [sub_eq_add_neg, block_eq_sum_levels, hg, block_eq_sum_levels (f := -g) hg.neg, wordSum, wordDerivative, iteratedFDeriv_neg_apply] using block_add_le (directions := directions) (q := q) (g := -g) hf hg.neg n x

end

variable {directions q} in
theorem block_comp_clm_le {L : CLM E F} {f} (hf : ContDiff ℝ ∞ f) n x :
    block directions q (L ∘ f) n x ≤ norm L*block directions q f n x := by
  simp [block_eq_sum_levels, hf, comp L.contDiff hf, wordSum, wordDerivative_comp_clm, mul_sum]
  gcongr
  apply le_opNorm L

variable (A : P → CLM E F) (f : P → E)
def wordCommutator {n} (w : Fin n → ι) :=
  wordDerivative directions (fun y ↦ A y $ f y) w-
    fun y ↦ A y $ wordDerivative directions f w y

def commutatorBlock n x :=
  ∑ w : Fin n → ι, baseSize directions q (wordCommutator directions A f w) x

theorem commutatorBlock_zero x : commutatorBlock directions q A f 0 x = 0 := by
  simp [commutatorBlock, wordCommutator, funext, baseSize, wordSum, wordDerivative]

variable (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f)
include hA hf
variable {directions q A f} in
theorem block_clm_apply_le n x :
    block directions q (fun y ↦ A y $ f y) n x ≤
      leibnizConvolution (coefficientBlock directions q A · x)
        (block directions q f · x) n := by
  induction n generalizing A f
  simp [leibnizConvolution, block_zero, coefficientBlock, baseSize]
  grw [← base_convolution_bound q (wordSum_nonneg directions A · x) (wordSum_nonneg directions f · x)]
  gcongr
  apply le_trans $ wordSum_bilinear_le directions (.id ℝ _) A f hA hf _ x
  grw [norm_id_le, one_mul]
  unfold leibnizConvolution wordSum
  positivity
  rename_i n ih
  rw [block_succ directions q _ $ by fun_prop]
  apply le_of_le_of_eq _ $ by simpa using product_step n (by intro; simp [coefficientBlock, block_succ, hA, mul_sum]; rfl) (block_succ directions q f hf · x) 1
  gcongr
  rw [directional_clm_apply directions hA hf]
  exact le_trans (block_add_le (by fun_prop) (by fun_prop) n x) $ add_le_add (ih hA $ by fun_prop) $ ih (by fun_prop) hf

theorem commutatorBlock_bound n x :
    commutatorBlock directions q A f n x ≤
      commutatorConvolution (coefficientBlock directions q A · x)
        (block directions q f · x) n := by
  induction n generalizing f
  simp [commutatorBlock_zero, commutatorConvolution_eq_sum]
  rename_i n ih
  rw [commutatorBlock, sum_words_snoc]
  apply le_of_le_of_eq _ $ by simpa using commutator_step n (by intro; simp [coefficientBlock, block_succ, hA, mul_sum]; rfl) (block_succ directions q f hf · x) 1
  gcongr
  refine le_trans ?_ $ add_le_add (ih _ $ by fun_prop) $ block_clm_apply_le (by fun_prop) hf n x
  simp [commutatorBlock, block, baseSize, ← sum_add_distrib]
  gcongr
  refine le_of_eq_of_le ?_ $ wordSum_add_le directions (sub (by fun_prop) $ by fun_prop) $ by fun_prop
  congr 1
  funext y
  simp (disch := fun_prop) [wordCommutator, wordDerivative_snoc, directional_clm_apply, wordDerivative_add]
  abel

variable (x) (Rc R C D : ℝ) (hRc : 0 ≤ Rc) (hRcR : Rc ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
include hRc hRcR hC hD
/-- A frozen-parameter product estimate. The field radius is unchanged. -/
theorem block_clm_apply_gevrey_at
    (hcoeff : ∀ n, coefficientBlock directions q A n x ≤ C*majorant Rc 0 n)
    d (hfield : ∀ n, block directions q f n x ≤ D*majorant R d n)
    n :
    block directions q (fun y ↦ A y $ f y) n x ≤ 3*C*D*majorant R d n :=
  le_trans (block_clm_apply_le hA hf n x) $ le_of_abs_le $ by
    simpa [leibnizConvolution] using sequence_product_majorant R C D (le_trans hRc hRcR) hC hD 0 d _ (fun k ↦ le_of_eq_of_le (abs_of_nonneg $ coefficientBlock_nonneg ..) $ le_trans (hcoeff k) $ by
      unfold majorant
      gcongr) (le_of_eq_of_le (abs_of_nonneg $ block_nonneg ..) $ hfield ·) n

variable {directions q A f R D Rc C} in
theorem block_clm_apply_gevrey (hcoeff : ∀ n x, coefficientBlock directions q A n x ≤ C*majorant Rc 0 n) {d} (hfield : ∀ n x, block directions q f n x ≤ D*majorant R d n) n x :
    block directions q (fun y ↦ A y $ f y) n x ≤ 3*C*D*majorant R d n := by
  apply block_clm_apply_gevrey_at
  solve_by_elim*

end
def sobolevInverseCost {A : Type*} [Semiring A] (I B : A) : ℕ → A
  | 0 => I
  | q+1 => I+sobolevInverseCost I B q+2^q*B*(sobolevInverseCost I B q)^2

theorem sobolevInverseCost_nonneg (I B : ℝ) (hI : 0 ≤ I) (hB : 0 ≤ B) q :
    0 ≤ sobolevInverseCost I B q := by
  induction q
  all_goals simp [sobolevInverseCost]
  all_goals positivity

theorem sobolevInverseCost_mono {I J B C : ℝ}
    (hI : 0 ≤ I) (hB : 0 ≤ B) (hIJ : I ≤ J) (hBC : B ≤ C) q :
    sobolevInverseCost I B q ≤ sobolevInverseCost J C q := by
  have := le_trans hB hBC
  induction q
  assumption
  have := sobolevInverseCost_nonneg I B hI hB ‹_›
  simp [sobolevInverseCost]
  gcongr

section
variable (directions : ι → P)
section
variable (ι : Type*)
def sobolevCoefficientRadius [Fintype ι] Rc :=
  4*(max 1 (card ι : ℝ)*Rc)

def sobolevCoefficientAmplitude [Fintype ι] q Rc C :=
  2^q*C*∑ k ∈ range (q+1), sobolevCoefficientRadius ι Rc^k*k !^2

end
theorem sobolevCoefficientRadius_nonneg Rc (hRc : 0 ≤ Rc) :
    0 ≤ sobolevCoefficientRadius ι Rc := by
  unfold sobolevCoefficientRadius
  positivity

theorem sobolevCoefficientAmplitude_nonneg q Rc C (hRc : 0 ≤ Rc) (hC : 0 ≤ C) :
    0 ≤ sobolevCoefficientAmplitude ι q Rc C := by
  unfold sobolevCoefficientAmplitude sobolevCoefficientRadius
  positivity

variable {directions} (hd : ∀ i, ‖directions i‖ ≤ 1) {q} {A : P → E} (hA : ContDiff ℝ ∞ A) {Rc C} (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hAb : HasDerivativeMajorant A Rc C 0)
include hd hA hRc hC hAb
/-- All actual fixed-Sobolev coefficient blocks have an unshifted factorial
bound after a single coefficient-radius enlargement. -/
theorem coefficientBlock_of_tensor_bound n x :
    coefficientBlock directions q A n x ≤
      sobolevCoefficientAmplitude ι q Rc C*majorant (sobolevCoefficientRadius ι Rc) 0 n := by
  rw [coefficientBlock, block_eq_sum_levels hA, sobolevCoefficientAmplitude, mul_assoc, mul_assoc, sum_mul, mul_sum _ _ C]
  gcongr
  unfold sobolevCoefficientRadius
  grw [← majorant_coarse_split _ (by positivity) k n]
  exact le_trans (sum_le_sum fun w _ ↦ le_mul_prod_of_opNorm_le_of_le (hAb _ x) fun i ↦ hd _) $ by
        simp [majorant, mul_pow]
        rw [mul_left_comm, mul_assoc]
        gcongr
        simp_all

theorem baseSize_of_tensor_bound x :
    baseSize directions q A x ≤ sobolevCoefficientAmplitude ι q Rc C :=
  le_trans (le_mul_of_one_le_left (baseSize_nonneg ..) $ one_le_pow₀ one_le_two) $ by simpa [coefficientBlock, block_zero, majorant] using coefficientBlock_of_tensor_bound hd hA hRc hC hAb 0 x
end

theorem block_comp_right {P Q E ι} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] (directions : ι → P) (A : CLM P Q)
    q {f : Q → E} (hf : ContDiff ℝ ∞ f) n x :
    block directions q (f ∘ A) n x = block (A ∘ directions) q f n (A x) := by
  simp [block_eq_sum_levels, hf, comp hf A.contDiff, wordSum, wordDerivative, iteratedFDeriv_comp_right A hf]

-- Merged_ParameterSobolevOperations

section
variable (ι : Type*)
def accelerationBlockAmplitude [Fintype ι] q
    Rc CA CB Cf Cv :=
  3*sobolevCoefficientAmplitude ι q Rc CA*
    (Cf+6*sobolevCoefficientAmplitude ι q Rc CB*Cv)

def inverseBlockCost [Fintype ι] q I Rc C D :=
  1+sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q*
    (sobolevCoefficientAmplitude ι q Rc C+D)

end
theorem sobolevCoefficientAmplitude_mono_all q {R C S D} (hR : 0 ≤ R) (hC : 0 ≤ C) (hRS : R ≤ S) (hCD : C ≤ D) :
    sobolevCoefficientAmplitude ι q R C ≤ sobolevCoefficientAmplitude ι q S D := by
  have := le_trans hC hCD
  unfold sobolevCoefficientAmplitude sobolevCoefficientRadius
  gcongr

section
variable (directions : ι → P) (q)
theorem block_linear_pair_le (L : CLM (E × F) G) a b (hL : ∀ p r, ‖L (p,r)‖ ≤ a*norm p+b*norm r) f g (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    n x :
    block directions q (fun y ↦ L (f y,g y)) n x ≤
      a*block directions q f n x+b*block directions q g n x := by
  simp (disch := fun_prop) [block_eq_sum_levels, wordSum, mul_sum, ← sum_add_distrib]
  gcongr
  exact le_of_eq_of_le (congrArg norm $ (wordDerivative_comp_clm L (by fun_prop) w x).trans $ congrArg L $ by simp [wordDerivative, iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt]) $ hL _ _

section
variable {directions q} {a : ℝ} {f g : P → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
include hf
theorem block_smul_le n x :
    block directions q (a • f ·) n x ≤ abs a *block directions q f n x := by
  apply le_trans $ block_comp_clm_le (L := lsmul ℝ ℝ a) hf n x
  grw [opNorm_lsmul_apply_le, norm_eq_abs]
  apply block_nonneg

variable {R C D d} (hb : ∀ n x, block directions q f n x ≤ C*majorant R d n) (hc : ∀ n x, block directions q g n x ≤ D*majorant R d n)
include hb
theorem block_smul_gevrey n x :
    block directions q (a • f ·) n x ≤ abs a *C*majorant R d n :=
  by grw [block_smul_le hf, hb, mul_assoc]

include hg hc in
theorem block_sub_gevrey n x :
    block directions q (f-g) n x ≤ (C+D)*majorant R d n :=
  by grw [block_sub_le hf hg, hb, hc, add_mul]
end

end
-- Merged_ParameterSobolevAcceleration
-- Merged_ParameterSobolevScaling

section
variable {κ : Type*}
  (directions : ι → P) (hd : ∀ i, ‖directions i‖ ≤ 1) (q) (A : P → CLEnd E) (u) (f) (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) (heq : ∀ y, A y (u y) = f y)

theorem block_eq_of_eventuallyEq {f g : P → E} {x} (h : f =ᶠ[nhds x] g) n : block directions q f n x = block directions q g n x :=
  by simp [block, baseSize, wordSum, wordDerivative, fun w k ↦ (show wordDerivative directions f w =ᶠ[_] wordDerivative directions g w from (h.iteratedFDeriv ℝ n).fun_comp (· _)).iteratedFDeriv ℝ k |>.eq_of_nhds]
@[simp] theorem block_zero_function n x :
    block directions q (fun _ ↦ (0 : E)) n x = 0 := by
  delta block baseSize wordSum wordDerivative
  simp

variable {directions q} in
theorem block_finset_sum_le {s} {f : κ → P → E}
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ $ f k) n x :
    block directions q (∑ k ∈ s, f k) n x ≤ ∑ k ∈ s, block directions q (f k) n x := by
  apply le_sum_of_subadditive_on_pred (block directions q · n x) _ _ _ (fun _ _ ↦ .add) f hf
  simp [Pi.zero_def]
  intros
  apply block_add_le
  all_goals assumption

include hf in
theorem block_normalize_bound A (hA : 0 < A) R C d n x (hb : block directions q f n x ≤ A*(C*majorant R d n)) :
    block directions q (A⁻¹ • f ·) n x ≤ C*majorant R d n :=
  by grw [block_smul_le hf, abs_inv, abs_of_pos hA, inv_mul_le_iff₀ hA, hb]

variable {directions q f} in
theorem block_restore_bound {g} (hf : ContDiff ℝ ∞ f) {A} (hA : 0 ≤ A) (he : ∀ y, g y = A • f y) {R C d} n x (hb : block directions q f n x ≤ C*majorant R d n) :
    block directions q g n x ≤ A*(C*majorant R d n) := by
  grw [funext he, block_smul_le hf, abs_of_nonneg hA, hb]

include hA hu hf heq
theorem block_inverse_gevrey_at x {inverse : CLEnd E} (hleft : ∀ v, inverse (A x v) = v)
    I {B C} D {M Rc} R
    (hM : 1 ≤ M) (hMC : sobolevInverseCost I B q*C ≤ M)
    (hMD : sobolevInverseCost I B q*D ≤ M)
    (hRc : 0 ≤ Rc) (hR : 2*M*(Rc+1) ≤ R)
    (hinv : norm inverse ≤ I) (hbase : baseSize directions q A x ≤ B)
    (hcoeff : ∀ j, coefficientBlock directions q A (j+1) x ≤ C*(Rc^(j+1)*(j+1)!^2))
    d (hforce : ∀ n, block directions q f n x ≤ D*majorant R d n)
    n : block directions q u n x ≤ majorant R (d+1) n := by
  have hI := le_trans (norm_nonneg inverse) hinv
  have hB := le_trans (baseSize_nonneg ..) hbase
  have := sobolevInverseCost_nonneg I B hI hB q
  have key {p v} (hv : ContDiff ℝ ∞ v) (hpq : p ≤ q) :
      baseSize directions p v x ≤ sobolevInverseCost I B p*baseSize directions p (fun y ↦ A y $ v y) x := by
    induction p generalizing v
    simpa [hleft, baseSize, wordSum_zero, sobolevInverseCost] using le_of_opNorm_le inverse hinv $ A x _
    rename_i p ih
    have := sobolevInverseCost_nonneg I B hI hB p
    have hAv := clm_apply hA hv
    grw [baseSize_succ hv, sobolevInverseCost, sum_le_sum fun i _ ↦ le_trans (ih (by fun_prop) $ by omega) $ mul_le_mul_of_nonneg_left (by
      simpa [leibnizConvolution, block_zero, coefficientBlock, eq_sub_of_add_eq (directional_clm_apply directions hA hv i).symm] using le_trans (block_sub_le (directions := directions) (q := p) (directional_contDiff directions hAv i) (by fun_prop) 0 x) $ add_le_add le_rfl $ block_clm_apply_le (directional_contDiff directions hA i) hv 0 x) this]
    simp [sum_add_distrib, ← mul_sum, ← sum_mul]
    grw [le_of_add_le_of_nonneg_right (baseSize_succ hAv x).ge $ norm_nonneg _, ← hleft $ v x, le_of_opNorm_le inverse hinv, norm_le_baseSize directions _ (A · _) x, le_of_add_le_of_nonneg_right (baseSize_succ hA x).ge $ norm_nonneg _, baseSize_mono directions A x hpq, hbase, ih hv $ le_of_lt hpq, baseSize_mono directions _ x p.le_succ]
    linarith
    all_goals apply baseSize_nonneg
  rcases funext heq with rfl
  apply inverse_sequence_majorant (coefficientBlock directions q A · x) _ _ _ C D M Rc R this hM hMC hMD hRc hR d (block_nonneg directions q u · x) hcoeff hforce
  intro n
  grw [← le_of_le_of_eq (commutatorBlock_bound directions q A u hA hu n x) $ commutatorConvolution_eq_sum ..]
  simp [block, commutatorBlock, ← sum_add_distrib, mul_sum]
  gcongr
  have := wordDerivative_contDiff directions hf w
  grw [key (by fun_prop) le_rfl]
  gcongr
  simpa [block_zero, wordCommutator] using block_sub_le (directions := directions) (q := q) (g := wordCommutator directions A u w) this (sub this $ by fun_prop) 0 x

variable {A u f} in
include hd in
/-- The source radius is chosen once from coefficient data; each inverse
application increases the grade by one without changing that radius. -/
theorem inverse_block_gevrey_of_tensor
    (inverse : P → CLEnd E) (hleft : ∀ x v, inverse x (A x v) = v)
    {I} Rc {C D} R (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hinv : ∀ x, ‖inverse x‖ ≤ I)
    (hcoeff : HasDerivativeMajorant A Rc C 0)
    (hR : 2*inverseBlockCost ι q I Rc C D*(sobolevCoefficientRadius ι Rc+1) ≤ R)
    d (hforce : ∀ n x, block directions q f n x ≤ D*majorant R d n)
    n x : block directions q u n x ≤ majorant R (d+1) n := by
  have := sobolevCoefficientAmplitude_nonneg (ι := ι) q Rc C hRc hC
  apply block_inverse_gevrey_at directions q A u f hA hu hf heq x (hleft x) I D R _ _ _ (sobolevCoefficientRadius_nonneg Rc hRc) hR (hinv x) (baseSize_of_tensor_bound hd hA hRc hC hcoeff x) (fun _ ↦ coefficientBlock_of_tensor_bound hd hA hRc hC hcoeff ..) d (hforce · x)
  all_goals
    unfold inverseBlockCost
    nlinarith [sobolevInverseCost_nonneg I _ (le_trans (norm_nonneg _) $ hinv x) this q]
end
end EulerParameterWordGevrey

-- Merged_PolynomialCostMajorant
namespace EulerPolynomialCost

/-! A fixed polynomial has one uniform power bound on the whole range
x ≥ 1. This extracts an actual degree and constant for scalar cost formulas. -/

variable (p : Polynomial ℝ)
def coefficientCost := 1+∑ n ∈ support p, |coeff p n|

variable {p} in
theorem coefficientCost_pos : 0 < coefficientCost p := by
  unfold coefficientCost
  positivity

theorem eval_bound x (hx : 1 ≤ x) :
    |eval x p| ≤ coefficientCost p*x^natDegree p := by
  grw [eval_eq_sum, Polynomial.sum, coefficientCost, add_mul, sum_mul, abs_sum_le_sum_abs]
  apply le_add_of_nonneg_of_le $ by positivity
  simp [abs_of_nonneg, le_trans zero_le_one hx]
  gcongr
  apply le_natDegree_of_mem_supp
  assumption

end EulerPolynomialCost

-- Merged_CoefficientCostMonotone
/-! Joint monotonicity and genuine polynomial formulas for fixed-order
coefficient and pressure constants. These give uniform parent-scale bounds. -/

-- Merged_TimeLpCoefficientMap
set_option maxSynthPendingDepth 5

/-!
# Dependence of the actual Bochner multiplier on its coefficient

The coefficient-to-operator map is constructed as a bounded linear map. Thus
parameter derivatives of time-dependent coefficients give actual operator-norm
derivatives, rather than an assumed regular family of solution operators.
-/

namespace EulerTimeLpCoefficientMap

variable (T) (hT : 0 ≤ T) (A B : P → IccPath T (CLM E F)) {n} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B)

theorem timeMultiplier_norm (A : IccPath T $ CLM E F) :
    ‖timeMultiplier hT A‖ ≤ norm A :=
  opNorm_le_bound _ (norm_nonneg A) $ timeMultiplier_apply_le T hT A

include hA
/-- Every order of actual coefficient regularity passes to operator norm regularity. -/
theorem contDiff_timeMultiplier :
    ContDiff ℝ n ( timeMultiplier hT $ A ·) :=
  by exact (timeMultiplierMap T hT).contDiff.comp hA

attribute [local fun_prop] contDiff_timeMultiplier
include hB in
/-- Arbitrary-order parameter regularity of the genuine H¹ frame transport. -/
theorem contDiff_productDerivative :
    ContDiff ℝ n (fun x ↦ productDerivative hT (A x) $ B x) := by
  unfold productDerivative
  fun_prop

end EulerTimeLpCoefficientMap

namespace EulerTimeLpCoefficientGevrey

open EulerTerminalTimePrimitive EulerTimeLpCoefficientMap

variable (T : ℝ) (hT : 0 ≤ T)

/-- A convenient polynomial bound for the genuine terminal primitive. -/
theorem primitive_norm_le_time : ‖primitiveTimeLp (E := E) hT‖ ≤ T := by
  grw [primitiveTimeLp_norm_le, sqrt_le_left hT]
  nlinarith

variable {T} {A B : P → IccPath T (CLM E F)} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) {R C D d} (ha : HasDerivativeMajorant A R C d) (hb : HasDerivativeMajorant B R D d)
include hA
/-- Actual multiplier derivatives retain the coefficient factorial bounds. -/
theorem timeMultiplier_bound
    (hb : HasDerivativeMajorant A R C d)
    n x :
    ‖iteratedFDeriv ℝ n ( timeMultiplier hT $ A ·) x‖ ≤ C * majorant R d n := by
  apply contraction_bound $ opNorm_le_bound _ zero_le_one $ by simpa [timeMultiplier] using timeMultiplier_norm T hT
  all_goals assumption

attribute [local fun_prop] contDiff_timeMultiplier
include hB ha hb in
/-- The genuine H¹ transport costs only the polynomial factor from terminal integration. -/
theorem productDerivative_bound
    n x :
    ‖iteratedFDeriv ℝ n (fun y ↦ productDerivative hT (A y) $ B y) x‖ ≤
      (T*D+C) * majorant R d n := by
  apply add_bound (by fun_prop) $ by fun_prop
  apply linear_bound_of_le (le_trans (norm_compL_flip_apply_le _) $ primitive_norm_le_time T hT) $ by fun_prop
  all_goals apply timeMultiplier_bound
  all_goals assumption

end EulerTimeLpCoefficientGevrey

-- Merged_TimeLpGramInverse

namespace EulerTimeLpGramInverse

open EulerTransverseGramInverse EulerTimeLpCoefficientMap EulerLpConvergence

variable {E : Type*} {U}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T) (hT : 0 ≤ T) (Q : IccPath T (CLM U E))
def gramOperator  :=
  (timeMultiplier hT Q).adjoint.comp $ timeMultiplier hT Q

theorem gramOperator_contDiff {P} [NormedAddCommGroup P] [NormedSpace ℝ P] T hT (Q : P → IccPath T (CLM U E)) {n} (hQ : ContDiff ℝ n Q) :
    ContDiff ℝ n fun x ↦ gramOperator T hT $ Q x := by
  have := contDiff_timeMultiplier T hT Q hQ
  exact (comp realAdjoint.contDiff this).clm_comp this

variable (c) (hc : 0 < c) (hQ : ∀ t v, c*norm v^2 ≤ ‖Q t v‖^2)
include hQ
theorem gramOperator_coercive u :
    c*norm u^2 ≤ inner ℝ (gramOperator T hT Q u) u := by
  simp [gramOperator, adjoint_inner_left]
  apply mul_norm_sq_le_of_ae
  filter_upwards [timeMultiplier_ae T hT Q u]
  aesop

variable {T} in
def gramSolver  :=
  coerciveInverse c hc $ gramOperator_coercive T hT Q c hQ

end EulerTimeLpGramInverse

section
variable {E : Type*} {U}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Taking the actual Hilbert adjoint preserves the multiplier constant. -/
theorem EulerOperatorGevreyCalculus.adjoint_bound {A : P → CLM U E} (hA : ContDiff ℝ ∞ A)
    {R C d}
    (hb : HasDerivativeMajorant A R C d)
    n x :
    ‖iteratedFDeriv ℝ n (fun y ↦ (A y).adjoint) x‖ ≤ C * majorant R d n := by
  apply contraction_bound (adjoint (E := U) (F := E)).toLinearIsometry.norm_toContinuousLinearMap_le
  all_goals assumption

namespace EulerTimeLpGramGevrey

open EulerTimeLpGramInverse EulerHilbertCoerciveParameter

/-- A polynomial top constant for coefficient amplitude `3 C²` and forcing amplitude `D`. -/
def gramCost (c C D : ℝ) := 1 + c⁻¹ * (3*C^2+D+1)

/-- The Gram solve is the actual smoothly parameterized coercive solution. -/
theorem gramSolution_contDiff T hT
    (Q : P → IccPath T (CLM U E))
    c hc (hLower : ∀ x t v, c*norm v^2 ≤ ‖Q x t v‖^2)
    {f} {n} (hQ : ContDiff ℝ n Q) (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (fun x ↦ gramSolver hT _ c hc (hLower x) $ f x) := by
  apply contDiff_coerciveSolution_variable
  apply gramOperator_contDiff
  all_goals assumption

end EulerTimeLpGramGevrey
end
