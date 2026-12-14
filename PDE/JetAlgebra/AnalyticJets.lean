import PDE.JetAlgebra.HolomorphicFamily
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare

/-!
# Weighted power-series jet spaces

Bessel–Clifford series, complex primitives, evaluation of weighted jet families as power series,
bounded product/primitive/radial-inverse operators on them, the associated evaluation algebra,
Neumann-series resolvents, and radial derivative identities.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes

open Filter MeasureTheory Set AxisCoefficientSpace AxisWeightEstimates Metric Window
-- === NavierStokes.AxisSeries ===
namespace AxisSeries
open Finset Real Summable Nat
variable (k n : ℕ) (t χ Y)
def term :=
  (-t) ^ n / (n ! * (n + k)! : ℝ)
def bessel k t := ∑' n : ℕ, term k n t
theorem term_norm_le (ht : |t| ≤ R) :
    ‖term k n t‖ ≤ R ^ n / n ! := by
  have := le_trans (abs_nonneg t) ht
  unfold term
  simp
  gcongr
  bound [factorial_pos $ n + k]
theorem summable_term : Summable (term k · t) := of_norm_bounded
    (summable_pow_div_factorial _)
    (term_norm_le k · t le_rfl)
theorem hasSum_tail :
    HasSum (fun n ↦ (-1) ^ n * term k (n + 1) (-t)) $ term k 0 t - bessel k t := by
  rw [bessel, (summable_term k t).tsum_eq_zero_add, sub_add_cancel_left]
  exact ((summable_nat_add_iff 1).2 $ summable_term k t).hasSum.neg.congr_fun fun n ↦ by
    unfold term
    simp
    ring
end AxisSeries
-- === NavierStokes.AnalyticPrimitive ===
def AnalyticPrimitive.primitive (g : ℂ → ℂ) z := z * ∫ t in 0..1, g (t * z)
-- === NavierStokes.AxisEvaluation ===
namespace AxisEvaluation
open Real Nat Function
variable {p : R2}
def polynomialJet (n k : ℕ) (Y : ℝ) :=
  n.descFactorial k * Y ^ (n - k)
def term {I ε} (A : AxisSpace I ε) k m n (p : R2) :=
  polynomialJet n k p.1 * jet (weight ε) A.1 n m p.2
def mixedSeries (A : AxisSpace I ε) k m (p : R2) :=
  ∑' n : ℕ, term A k m n p
variable (I : Window)
section
variable {I ε} (A : AxisSpace I ε)
def profile (p : R2) :=
  ∑' n : ℕ, p.1 ^ n * coefficient A n p.2
theorem mixedSeries_zero :
    mixedSeries A 0 0 = profile A := by
  funext p
  unfold mixedSeries profile term polynomialJet coefficient
  simp
end
def majorant (ε C R : ℝ) (k m n : ℕ) :=
  C * ε⁻¹ ^ m * m ! * (m + 1) ^ m *
    ((n + 1) ^ (k + m) * (R / 20) ^ n)
theorem summable_majorant (hR : 1 ≤ R) (hR20 : R < 20) :
    Summable $ majorant ε C R k m :=
  .mul_left _ $ (((summable_nat_add_iff 1).2 $ summable_pow_mul_geometric_of_norm_lt_one (k + m) (r := R / 20) $ abs_lt.2 ⟨by linarith, by linarith⟩).div_const $ R / 20).congr fun n ↦ by
    push_cast
    field_simp
    ring
def strip (R : ℝ) :=
  Ioo (-R) R ×ˢ Ioo I.left I.right
theorem strip_isOpen : IsOpen $ strip I R :=
  isOpen_Ioo.prod isOpen_Ioo
def jetBound ε R k m := ∑' n : ℕ, majorant ε 1 R k m n
variable {I ε} (heq3 : 0 < ε) (A : AxisSpace I ε)
include heq3
theorem term_bound (hR : 1 ≤ R) k m n (hp : abs p.1 ≤ R) :
    ‖term A k m n p‖ ≤ majorant ε ‖A‖ R k m n := by
  rw [term, norm_mul, majorant]
  refine le_of_le_of_eq (?_ : _ ≤ (n + 1) ^ k * R ^ n * ((1 / 20) ^ n * ε⁻¹ ^ m * m ! * ((m + 1) ^ m * (n + 1) ^ m) * norm A)) $ by ring
  gcongr
  unfold polynomialJet
  simp
  gcongr
  exact_mod_cast le_trans (descFactorial_le_pow n k) $ Nat.pow_le_pow_left n.le_succ k
  grw [hp]
  exact pow_le_pow_right₀ hR $ n.sub_le k
  rw [jet, norm_mul, norm_of_nonneg $ le_of_lt $ weight_pos heq3 n m]
  gcongr
  apply le_trans (_root_.div_le_self (by bound) $ by bound)
  gcongr
  rw [← mul_pow]
  exact_mod_cast le_trans (choose_le_pow (n + m) m) $ Nat.pow_le_pow_left (by nlinarith) m
  exact A.1.norm_coe_le_norm _
theorem mixedSeries_summable k m (hp : p.1 ∈ Ioo (-20) 20) :
    Summable (term A k m · p) :=
  .of_norm_bounded (summable_majorant le_sup_left $ max_lt one_lt_ofNat $ abs_lt.2 hp) (term_bound heq3 A le_sup_left k m · le_sup_right)
open ContinuousLinearMap (fst snd) in
theorem mixedSeries_hasFDerivAt k m (hp : p ∈ strip I 20) :
    HasFDerivAt (mixedSeries A k m)
      (mixedSeries A (k + 1) m p • fst ℝ ℝ ℝ + mixedSeries A k (m + 1) p • snd ℝ ℝ ℝ) p := by
  have hs := (mixedSeries_summable heq3 A · · hp.1)
  choose R hR hR20 using exists_between $ max_lt one_lt_ofNat $ abs_lt.mpr hp.1
  have hp : p ∈ strip I R := ⟨abs_lt.mp $ lt_of_le_of_lt le_sup_right hR, hp.2⟩
  replace hR := le_trans le_sup_left hR.le
  have hd := hasFDerivAt_tsum_of_isPreconnected
    (((summable_majorant hR hR20).mul_right _).add $ (summable_majorant hR hR20).mul_right _) (strip_isOpen I) (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (fun n x hx ↦ by
        convert! (((hasDerivAt_pow _ _).const_mul _).comp_hasFDerivAt x $ hasFDerivAt_fst).mul (((hasDerivWithinAt_jet A _ _ $ Ioo_subset_Icc_self hx.2).hasDerivAt
    $ Icc_mem_nhds hx.2.1 hx.2.2).comp_hasFDerivAt x $ hasFDerivAt_snd (𝕜 := ℝ)) using 1
        ext
        all_goals simp [term, polynomialJet, descFactorial_succ]
        grind)
    (fun n x hx ↦ norm_add_le_of_le
      (le_trans (norm_smul_le _ $ fst ℝ ℝ ℝ) $ mul_le_mul_of_nonneg_right (term_bound heq3 A hR (k + 1) m n $ le_of_lt $ abs_lt.mpr hx.1) $ norm_nonneg _)
      $ le_trans (norm_smul_le _ $ snd ℝ ℝ ℝ) $ mul_le_mul_of_nonneg_right (term_bound heq3 A hR k (m + 1) n $ le_of_lt $ abs_lt.mpr hx.1) $ norm_nonneg _)
    hp (hs k m) hp
  rwa [(((hs _ _).hasSum.smul_const _).add $ (hs _ _).hasSum.smul_const _).tsum_eq] at hd
theorem profile_hasSum (hp : p ∈ strip I 20) :
    HasSum (fun n ↦ p.1 ^ n * coefficient A n p.2) $ profile A p := by
  simpa [term, polynomialJet, coefficient, profile] using (mixedSeries_summable heq3 A 0 0 hp.1).hasSum
theorem mixedSeries_sub B k m (hp : p.1 ∈ Ioo (-20) 20) :
    mixedSeries (A - B) k m p = mixedSeries A k m p - mixedSeries B k m p := by
  unfold mixedSeries term
  simp [mul_sub]
  exact (mixedSeries_summable heq3 A k m hp).tsum_sub $ mixedSeries_summable heq3 B k m hp
theorem mixedSeries_smooth k m (hp : p ∈ strip I 20) :
    SmAt (mixedSeries A k m) p := by
  have h := (strip_isOpen I).mem_nhds hp
  apply contDiffAt_infty.mpr
  intro r
  induction r generalizing k m
  exact contDiffAt_zero.mpr ⟨_, h, fun x hx ↦ (mixedSeries_hasFDerivAt heq3 A k m hx).continuousAt.continuousWithinAt⟩
  rename_i ih
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨_, ⟨_, h, fun x hx ↦ mixedSeries_hasFDerivAt heq3 A k m hx⟩, ((ih (k + 1) m).smul contDiffAt_const).add $ (ih k $ m + 1).smul contDiffAt_const⟩
theorem profile_smooth : SmOn (profile A) $ strip I 20 :=
  fun _p hp ↦ mixedSeries_zero A ▸ (mixedSeries_smooth heq3 A 0 0 hp).contDiffWithinAt
theorem jetBound_nonneg k m :
    0 ≤ jetBound ε 5 k m := by
  unfold jetBound majorant
  positivity
theorem mixedSeries_bound k m (hp : abs p.1 ≤ 5) :
    ‖mixedSeries A k m p‖ ≤ jetBound ε 5 k m * norm A :=
  le_of_le_of_eq (tsum_of_norm_bounded (summable_majorant one_le_ofNat $ by norm_num).hasSum (term_bound heq3 A one_le_ofNat k m · hp)) $ by
    unfold jetBound majorant
    rw [← tsum_mul_right]
    congr 1
    ext
    ring
theorem mixedSeries_sub_bound {B} k m (hp : abs p.1 ≤ 5) :
    ‖mixedSeries A k m p - mixedSeries B k m p‖ ≤
      jetBound ε 5 k m * ‖A - B‖ :=
  mixedSeries_sub heq3 A B k m (abs_lt.1 $ lt_of_le_of_lt hp $ by norm_num) ▸ mixedSeries_bound heq3 (A - B) k m hp
variable (k m r) {Y η : ℝ} (hY : Y ∈ Ioo (-20) 20) (hetaq2 : η ∈ Ioo I.left I.right)
include hY hetaq2
theorem mixedSeries_hasDerivAt :
    HasDerivAt (fun y ↦ mixedSeries A k m (y, η)) (mixedSeries A (k + 1) m (Y, η)) Y ∧
      HasDerivAt (fun x ↦ mixedSeries A k m (Y, x)) (mixedSeries A k (m + 1) (Y, η)) η := by
  have h := mixedSeries_hasFDerivAt heq3 A k m $ mk_mem_prod hY hetaq2
  constructor
  simpa [comp_def] using (h.comp Y $ hasFDerivAt_prodMk_left Y η).hasDerivAt
  simpa [comp_def] using (h.comp η $ hasFDerivAt_prodMk_right Y η).hasDerivAt
theorem iteratedDeriv_eta :
    iteratedDeriv r (fun x ↦ mixedSeries A k m (Y, x)) η =
      mixedSeries A k (m + r) (Y, η) := by
  induction r generalizing η
  simp
  rename_i ih
  rw [iteratedDeriv_succ, EventuallyEq.deriv_eq $ eventually_of_mem (isOpen_Ioo.mem_nhds hetaq2) @ih]
  exact (mixedSeries_hasDerivAt heq3 A k _ hY hetaq2).2.deriv
end AxisEvaluation
-- === NavierStokes.AxisOperators ===
private local instance (I) (ε) : NormedAddCommGroup (AxisSpace I ε) := inferInstance
private local instance (I) (ε) : NormedSpace ℝ (AxisSpace I ε) := inferInstance
namespace AxisOperators
open Finset Finset.Nat Nat
open HasDerivWithinAt (fun_sum)
variable {x} {I : Window}
theorem hasDerivWithinAt_leibnizSum {f g : ℕ → Rfn} (hf : ∀ k, HasDerivWithinAt (f k) (f (k + 1) x) s x) (hg : ∀ k, HasDerivWithinAt (g k) (g (k + 1) x) s x) m :
    HasDerivWithinAt (fun y ↦ ∑ kl ∈ antidiagonal m, c * m.choose kl.1 * f kl.1 y * g kl.2 y)
      (∑ kl ∈ antidiagonal (m + 1), c * (m + 1).choose kl.1 * f kl.1 x * g kl.2 x) s x := by
  convert! fun_sum (u := antidiagonal m) fun kl _ ↦ ((hf kl.1).const_mul $ c * m.choose kl.1).fun_mul $ hg kl.2 using 1
  have := sum_antidiagonal_choose_succ_mul (c * f · x * g · x) m
  simp only [mul_assoc, mul_left_comm _ c] at *
  rw [this, add_comm, ← sum_add_distrib]
  exact sum_congr rfl fun ij hij ↦ by rw [← choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm]
abbrev inputJet {ε} (A : AxisSpace I ε) (n m : ℕ) : Rfn := jet (weight ε) A.1 n m
attribute [local fun_prop] continuous_jet
def productFamily {ε} (A B : AxisSpace I ε) n m x :=
  jetProduct (inputJet A · · x) (inputJet B · · x) n m
def primitiveScale : Nseq | 0 => 0 | n + 1 => 1 / (n + 1)
def inverseScale (r : ℕ) : Nseq | 0 => 0 | n + 1 => 1 / radialDivisor r n
def multiplyYScale : Nseq | 0 => 0 | _ + 1 => 1
def differentialFamily {ε} (r p : ℕ) (d : Nseq) (A B : AxisSpace I ε) : ℕ → ℕ → Rfn
  | 0, _, _ => 0
  | n + 1, m, x => ∑ ij ∈ antidiagonal n, ∑ kl ∈ antidiagonal m,
      d ij.2 / radialDivisor r n * m.choose kl.1 * inputJet A ij.1 (p + kl.1) x * inputJet B ij.2 kl.2 x

variable {ε : ℝ} (he : 0 < ε)
include he
theorem inputJet_bound (A : AxisSpace I ε) n m x :
    |inputJet A n m x| ≤ norm A * weight ε n m := by
  have := weight_pos he n m
  unfold inputJet jet
  rw [abs_mul, abs_of_pos this, mul_comm]
  gcongr
  exact A.1.norm_coe_le_norm _
theorem bil {A B : AxisSpace I ε} (ha : 0 ≤ a) :
    |a * inputJet A i k x * inputJet B j l x| ≤ norm A * norm B * (a * weight ε i k * weight ε j l) := by
  simp only [abs_mul, abs_of_nonneg ha]
  have := weight_pos he i k
  grw [inputJet_bound he A, inputJet_bound he B]
  linarith
theorem jetProduct_le (A B : AxisSpace I ε) x n m :
    |productFamily A B n m x| ≤ 64 * norm A * norm B * weight ε n m := by
  unfold productFamily
  apply le_trans (le_trans (abs_sum_le_sum_abs _ _) $ sum_le_sum fun _ _ ↦ le_trans (abs_sum_le_sum_abs _ _) $ sum_le_sum fun _ _ ↦ bil he $ cast_nonneg _)
  have := mul_le_mul_of_nonneg_left (productWeightSum_le he n m) $ mul_nonneg (norm_nonneg A) $ norm_nonneg B
  simp only [productWeightSum, mul_sum] at this
  linarith
theorem inputJet_ext {u v : AxisSpace I ε}
    (h : ∀ n x, x ∈ interval I → inputJet u n 0 x = inputJet v n 0 x) : u = v :=
  Subtype.ext $ BoundedContinuousFunction.ext fun ⟨⟨n, m⟩, x⟩ ↦ by
    simp only [← normalized_derivative fun n m ↦ ne_of_gt $ weight_pos he n m]
    exact congrArg (· / _) $ iteratedDerivWithin_congr (h n) x.2

section
variable {c : Nseq} {source : ℕ → ℕ} {offset K}
  (hweight : ∀ n m, |c n| * weight ε (source n) (offset + m) ≤ K * weight ε n m)

section
variable (A : AxisSpace I ε)
def rowVal :=
  ofJetFamily (weight_pos he) (fun n m x ↦ c n * inputJet A (source n) (offset + m) x)
    (by
      intros
      unfold inputJet
      fun_prop)
    (fun n m _ hx ↦ (hasDerivWithinAt_jet _ _ _ hx).const_mul _)
    (K * norm A) fun n m x _ ↦ by
      rw [abs_mul]
      grw [inputJet_bound he ..]
      nlinarith [hweight n m, norm_nonneg A]

theorem jet_rowVal n m (hx : x ∈ interval I) :
    inputJet (rowVal he hweight A) n m x =
      c n * inputJet A (source n) (offset + m) x := by
  apply jet_ofJetFamily
  exact hx

theorem norm_rowVal_le :
    ‖rowVal he hweight A‖ ≤ K * norm A := norm_ofJetFamily_le ..

end
variable (I) in
def rowLift : AxisSpace I ε →L[ℝ] AxisSpace I ε := by
  refine LinearMap.mkContinuous ⟨⟨rowVal he hweight, ?_⟩, ?_⟩ K $ norm_rowVal_le he hweight
  all_goals
    intros
    exact inputJet_ext he $ by simp +contextual [inputJet, jet_rowVal, mul_add, mul_left_comm]

end

section
variable {val : AxisSpace I ε → AxisSpace I ε → ℕ → ℕ → Rfn} {K}
  (hcont : ∀ A B n m, ContinuousOn (val A B n m) I.interval)
  (hder : ∀ A B n m x, x ∈ interval I → HasDerivWithinAt (val A B n m) (val A B n (m + 1) x) I.interval x)
  (haL : ∀ A B C n m x, val (A + B) C n m x = val A C n m x + val B C n m x)
  (hsL : ∀ c A B n m x, val (c • A) B n m x = c * val A B n m x)
  (haR : ∀ A B C n m x, val A (B + C) n m x = val A B n m x + val A C n m x)
  (hsR : ∀ c A B n m x, val A (c • B) n m x = c * val A B n m x)
  (hbd : ∀ A B n m x, x ∈ interval I → |val A B n m x| ≤ K * norm A * norm B * weight ε n m)

def bilinVal A B :=
  ofJetFamily (weight_pos he) (val A B) (hcont A B) (hder A B)
    (K * norm A * norm B) $ hbd A B

theorem jet_bilinVal A B n m (hx : x ∈ interval I) :
    inputJet (bilinVal he hcont hder hbd A B) n m x = val A B n m x := by
  apply jet_ofJetFamily
  exact hx

variable (I) in
def bilinearLift : AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε := by
  have hNB A B :
      ‖bilinVal he hcont hder hbd A B‖ ≤ K * norm A * norm B := norm_ofJetFamily_le ..
  refine (LinearMap.mk₂ ℝ (bilinVal he hcont hder hbd) ?_ ?_ ?_ ?_).mkContinuous₂ K hNB
  all_goals
    intros
    exact inputJet_ext he $ by simp +contextual [inputJet, jet_bilinVal, haL, hsL, haR, hsR]

theorem jet_bilinearLift A B n m (hx : x ∈ interval I) :
    inputJet (bilinearLift I he hcont hder haL hsL haR hsR hbd A B) n m x = val A B n m x := by
  apply jet_bilinVal
  all_goals assumption
end

variable (I)
def product : AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε := by
  refine bilinearLift I he (val := productFamily) (K := 64)
    (by
      intros
      unfold productFamily jetProduct
      fun_prop)
    (fun A B n m _ hx ↦ by
      unfold productFamily jetProduct inputJet
      simpa using fun_sum (u := antidiagonal n) fun ij _ ↦ hasDerivWithinAt_leibnizSum (c := 1) (hasDerivWithinAt_jet A ij.1 · hx) (hasDerivWithinAt_jet B ij.2 · hx) m) ?_ ?_ ?_ ?_
    (by
      intros
      exact jetProduct_le he ..)
  all_goals
    intros
    unfold productFamily jetProduct inputJet
    simp [add_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm, mul_assoc]

theorem average_row_bound (n m : ℕ) : |1 / (n + 1 : ℝ)| * weight ε n (0 + m) ≤ 1 * weight ε n m := by
  rw [zero_add, one_mul, abs_of_pos one_div_pos_of_nat, one_div_mul_eq_div]
  exact div_le_self (by
    unfold weight
    positivity) $ by linarith
theorem wshift i k : weight ε i (1 + k) ≤ 80 / ε * (i + 1) * weight ε (i + 1) k := by
  rw [add_comm 1 k]
  exact le_of_eq_of_le (show weight ε i (k + 1) = _ * ((i + 2) ^ 2 * (k + 1) ^ 2 / (4 * (i + 1) ^ 2 * (k + 2) ^ 2)) by
    unfold weight
    rw [← choose_symm_add, ← choose_symm_add, cast_add_choose, cast_add_choose, show i + 1 + k = i + (k + 1) by omega, factorial_succ, factorial_succ, pow_succ ε⁻¹]
    push_cast
    field_simp
    ring) $ mul_le_of_le_one_right (by
    unfold weight
    positivity) $ div_le_one_of_le₀ (by
    gcongr
    all_goals nlinarith [i.cast_nonneg (α := ℝ)]) $ by positivity
variable (r) (hr : 1 ≤ r)
def regularInverse : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  rowLift I he (c := inverseScale r) (source := pred) (offset := 0) (K := 80) fun n m ↦ by
  cases n
  unfold inverseScale weight
  simp
  positivity
  rename_i n
  simpa [inverseScale, abs_of_pos $ radialDivisor_pos hr n] using le_trans (mul_le_of_le_one_left (weight_pos he n m).le $ inv_le_one_of_one_le₀ $ show 1 ≤ radialDivisor r n by
    unfold radialDivisor
    norm_cast
    nlinarith) $ weight_radial_shift he n m
def average : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  rowLift I he $ average_row_bound he
def primitive : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  rowLift I he (c := primitiveScale) (source := pred) (offset := 0) (K := 80) fun n m ↦ by
    cases n
    unfold primitiveScale weight
    simp
    positivity
    unfold primitiveScale
    simpa using le_trans (average_row_bound he _ m) $ by simpa using weight_radial_shift he _ m
def parameterPrimitive : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  rowLift I he (c := primitiveScale) (source := pred) (offset := 1) (K := 80 / ε) fun n m ↦ by
    cases n
    unfold primitiveScale weight
    simp
    positivity
    rename_i n
    have := wshift he n m
    rw [primitiveScale, Nat.pred_succ, abs_of_pos one_div_pos_of_nat, one_div_mul_eq_div, div_le_iff₀ $ by positivity]
    linarith
def mulY : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  rowLift I he (c := multiplyYScale) (source := pred) (offset := 0) (K := 80) fun n m ↦ by
    cases n
    all_goals simp [multiplyYScale, weight_radial_shift he]
    unfold weight
    positivity
theorem jet_regularInverse_zero {I} A m (hx : x ∈ interval I) :
    inputJet (regularInverse I he r hr A) 0 m x = 0 := by
  unfold regularInverse rowLift
  simp [jet_rowVal, inverseScale, hx]
theorem jet_regularInverse_succ {I} A n m (hx : x ∈ interval I) :
    inputJet (regularInverse I he r hr A) (n + 1) m x = inputJet A n m x / radialDivisor r n := by
  unfold regularInverse rowLift
  simp [jet_rowVal, inverseScale, hx]
  ring

def differentialLift r p (hr : 1 ≤ r) (d b : Nseq) C
    (hd : ∀ j, 0 ≤ d j) (hC : 0 ≤ C)
    (hshift : ∀ i k, weight ε i (p + k) ≤ C * b i * weight ε (i + 1) k)
    (hfactor : ∀ n i j, i + j = n → b i * d j ≤ radialDivisor r n) :
    AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε := by
  refine bilinearLift I he (val := differentialFamily r p d) (K := 64 * C)
    (fun A B n m ↦ by
      cases n
      exact continuousOn_const
      unfold differentialFamily inputJet
      fun_prop)
    (fun A B n m x hx ↦ by
      cases n
      exact hasDerivWithinAt_const ..
      exact fun_sum fun ij _ ↦ hasDerivWithinAt_leibnizSum (fun k ↦ hasDerivWithinAt_jet A ij.1 (p + k) hx)
            (hasDerivWithinAt_jet B ij.2 · hx) m) ?_ ?_ ?_ ?_
    fun A B n m x _ ↦ by
      rcases n with _ | n
      simp [differentialFamily, -AddSubgroupClass.coe_norm]
      unfold weight
      positivity
      have := radialDivisor_pos hr n
      refine le_trans (?_ : _ ≤ norm A * norm B * C * shiftedProductWeightSum ε n m) ?_
      simp only [shiftedProductWeightSum, mul_sum]
      exact le_trans (abs_sum_le_sum_abs _ _) $ sum_le_sum fun ij hij ↦ le_trans (abs_sum_le_sum_abs _ _) $ sum_le_sum fun kl _ ↦ by
        have h1 := hd ij.2
        have := weight_pos he ij.2 kl.2
        exact le_of_le_of_eq (le_trans (bil he $ by positivity) $ mul_le_mul_of_nonneg_left (by
          grw [hshift]
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left (hfactor _ _ _ $ mem_antidiagonal.mp hij) $ mul_nonneg (mul_nonneg hC $ cast_nonneg $ m.choose kl.1) $ mul_nonneg (weight_pos he (ij.1 + 1) kl.1).le this.le]) $ by positivity) (mul_assoc ..).symm
      grw [show shiftedProductWeightSum ε n m ≤ productWeightSum ε (n + 1) m by
        unfold productWeightSum
        rw [sum_antidiagonal_succ]
        exact le_add_of_nonneg_left $ by
          unfold weight
          positivity, productWeightSum_le he]
      grind
  all_goals
    intro _ _ _ n _ _
    unfold differentialFamily inputJet
    cases n
    all_goals simp [add_mul, mul_add, sum_add_distrib, mul_sum, mul_left_comm, mul_assoc]

def inverseMixed : AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  differentialLift I he r 1 hr (·) (· + 1) (80 / ε)
    cast_nonneg (by positivity) (wshift he)
    $ by
      intros
      unfold radialDivisor
      norm_cast
      nlinarith
def inverseParamProduct : AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  differentialLift I he r 1 hr (fun _ ↦ 1) (· + 1) (80 / ε)
    (by simp) (by positivity) (wshift he)
    $ by
      intros
      unfold radialDivisor
      norm_cast
      nlinarith
def inverseDotProduct : AxisSpace I ε →L[ℝ] AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  differentialLift I he r 0 hr (·) (fun _ ↦ 1) 80
    cast_nonneg (by norm_num) (by simpa using weight_radial_shift he)
    $ by
      intros
      unfold radialDivisor
      norm_cast
      nlinarith
end AxisOperators
-- === NavierStokes.AxisEvaluationAlgebra ===
namespace AxisEvaluationAlgebra
open AxisEvaluation AxisOperators Finset
theorem powerSeries_mul {f g : Nseq}
    (hf : HasSum (fun n ↦ Y ^ n * f n) F) (hg : HasSum (fun n ↦ Y ^ n * g n) G) :
    F * G = ∑' n, Y ^ n * ∑ ij ∈ antidiagonal n, f ij.1 * g ij.2 := by
  rw [← hf.tsum_eq, ← hg.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf.summable.norm hg.summable.norm]
  simp [mul_sum]
  exact tsum_congr fun n ↦ sum_congr rfl fun ij hij ↦ by
    rw [← mem_antidiagonal.1 hij]
    ring
def radialValue (r : ℕ) (A : AxisSpace I ε) (p : R2) :=
  p.1 * mixedSeries A 2 0 p + r * mixedSeries A 1 0 p
variable (heq3 : 0 < ε) (hp : p ∈ strip I 20) (hetaq2 : p.2 ∈ interval I) (A B : AxisSpace I ε) (r) (hr : 1 ≤ r)

theorem radialValue_smul :
    radialValue r (c • A) p = c * radialValue r A p := by
  unfold radialValue mixedSeries term
  simp [mul_left_comm _ c, tsum_mul_left]
  ring
include heq3 hp
theorem radialValue_sub :
    radialValue r (A - B) p = radialValue r A p - radialValue r B p := by
  simp [radialValue, mixedSeries_sub heq3, hp.1]
  ring
theorem radialValue_add :
    radialValue r (A + B) p = radialValue r A p + radialValue r B p := by
  rw [← sub_eq_iff_eq_add, ← radialValue_sub heq3 hp, add_sub_cancel_right]
theorem radialValue_series :
    radialValue r A p =
      ∑' n, radialDivisor r n * p.1 ^ n * coefficient A (n + 1) p.2 := by
  have h k := (mixedSeries_summable heq3 A k 0 hp.1).mul_left
  unfold radialValue mixedSeries
  rw [← tsum_mul_left, ← tsum_mul_left, ← (h 2 p.1).tsum_add $ h 1 r, ((h 2 p.1).add $ h 1 r).tsum_eq_zero_add]
  unfold term polynomialJet
  simp
  congr 1
  ext n
  cases n
  all_goals
    unfold radialDivisor coefficient
    simp [pow_succ]
  ring
include hetaq2
theorem profile_product :
    profile (product I heq3 A B) p = profile A p * profile B p := by
  rw [powerSeries_mul (profile_hasSum heq3 A hp) $ profile_hasSum heq3 B hp]
  unfold profile coefficient product
  simp [jet_bilinearLift, productFamily, jetProduct, hetaq2]
theorem radialValue_regularInverse :
    radialValue r (regularInverse I heq3 r hr A) p = profile A p := by
  rw [radialValue_series heq3 hp]
  congr 1
  ext n
  simp [coefficient, jet_regularInverse_succ, hetaq2]
  have := radialDivisor_pos hr n
  field_simp
theorem radialValue_differential
    (hg : HasSum (fun n ↦ p.1 ^ n * (d n * coefficient B n p.2)) G) :
    radialValue s (differentialLift I heq3 s q hs d b C hd hC hshift hfactor A B) p = mixedSeries A 0 q p * G := by
  rw [radialValue_series heq3 hp, powerSeries_mul (by simpa [mixedSeries, term, polynomialJet] using (mixedSeries_summable heq3 A 0 q hp.1).hasSum : HasSum _ $ mixedSeries A 0 q p) hg]
  congr 1
  ext n
  unfold coefficient differentialLift
  simp [jet_bilinearLift, hetaq2, differentialFamily, mul_sum]
  congr 1
  ext
  have := radialDivisor_pos hs n
  field_simp
theorem radialValue_param :
    radialValue r (inverseParamProduct I heq3 r hr A B) p = mixedSeries A 0 1 p * profile B p :=
  radialValue_differential heq3 hp hetaq2 _ _ $ by simpa using profile_hasSum heq3 B hp
theorem radialValue_dot :
    radialValue r (differentialLift I heq3 r q hr (·) b C hd hC hshift hfactor A B) p = mixedSeries A 0 q p * (p.1 * mixedSeries B 1 0 p) :=
  radialValue_differential heq3 hp hetaq2 _ _ (((mixedSeries_summable heq3 B 1 0 hp.1).hasSum.mul_left p.1).congr_fun fun n ↦ by
    cases n
    all_goals
      unfold term polynomialJet coefficient
      simp
    ring)
theorem primitive_Y_value :
    mixedSeries (primitive I heq3 A) 1 0 p = profile A p := by
  rw [mixedSeries, (mixedSeries_summable heq3 _ 1 0 hp.1).tsum_eq_zero_add]
  unfold term polynomialJet primitive rowLift
  simp [jet_rowVal, primitiveScale, hetaq2]
  congr 1
  ext
  field_simp
  rfl
theorem profile_mulY :
    profile (mulY I heq3 A) p = p.1 * profile A p ∧ profile (primitive I heq3 A) p = p.1 * profile (average I heq3 A) p := by
  constructor
  all_goals
    unfold profile
    rw [(profile_hasSum heq3 _ hp).summable.tsum_eq_zero_add, ← tsum_mul_left]
    unfold coefficient
    simp [mulY, primitive, AxisOperators.average, rowLift, jet_rowVal, multiplyYScale, primitiveScale, hetaq2, pow_succ]
    congr 1
    ext
    ring
theorem profile_parameterPrimitive :
    profile (parameterPrimitive I heq3 A) p = mixedSeries (primitive I heq3 A) 0 1 p := by
  unfold profile mixedSeries term polynomialJet coefficient parameterPrimitive primitive rowLift
  simp [jet_rowVal, hetaq2]
theorem primitive_integral :
    profile (primitive I heq3 A) p = ∫ y in 0..p.1, profile A (y, p.2) := by
  have hd B y (hy : y ∈ uIcc 0 p.1) := (mixedSeries_hasDerivAt heq3 B 0 0 (ordConnected_Ioo.uIcc_subset (by norm_num) hp.1 hy) hp.2).1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ by simpa [mixedSeries_zero, primitive_Y_value heq3 (mk_mem_prod (ordConnected_Ioo.uIcc_subset (by norm_num) hp.1 hy) hp.2) hetaq2] using hd (primitive I heq3 A) y hy)
    (ContinuousOn.intervalIntegrable fun y hy ↦ by simpa [mixedSeries_zero] using (hd A y hy).continuousAt.continuousWithinAt)]
  unfold profile coefficient primitive rowLift
  simp [zero_pow_eq, jet_rowVal, primitiveScale, hetaq2]
end AxisEvaluationAlgebra
-- === NavierStokes.AxisResolvent ===
namespace AxisResolvent
open AxisOperators Finset

variable (I) {ε} (he : 0 < ε) (χ : AxisSpace I ε)
def naturalOperator :=
  (1 / 2 : ℝ) • (regularInverse I he 2 one_le_two).comp (product I he χ)
def naturalResolvent : AxisSpace I ε →L[ℝ] AxisSpace I ε :=
  ∑' k : ℕ, (-naturalOperator I he χ) ^ k

theorem naturalResolvent_equation A :
    naturalResolvent I he χ A + naturalOperator I he χ (naturalResolvent I he χ A) = A := by
  let T := -naturalOperator I he χ
  have hpow k A :
      (∀ x ∈ interval I, ∀ n < k, ∀ m, inputJet ((T ^ k) A) n m x = 0) ∧
        ‖(T ^ k) A‖ ≤ (2560 * norm χ) ^ k / k.factorial * norm A := by
    induction k
    simp [-AddSubgroupClass.coe_norm]
    rename_i k ih
    rw [pow_succ', mul_apply_eq_comp]
    generalize (T ^ k) A = B at ih ⊢
    have hQ n m x (hx : x ∈ interval I) : inputJet (T B) (n + 1) m x = -(1 / 2) * (productFamily χ B n m x / radialDivisor 2 n) := by
      unfold T naturalOperator product
      simp [inputJet, ← neg_smul, jet_regularInverse_succ, jet_bilinearLift, hx]
    refine (fun hvan ↦ ⟨hvan, le_trans ((norm_le_iff_derivative_bound (weight_pos he) _ (C := 2560 * norm χ / (k + 1) * norm B) $ by positivity).2 fun n m x ↦ ?_) $ le_of_le_of_eq (mul_le_mul_of_nonneg_left ih.2 $ by positivity) $ by
      simp [Nat.factorial_succ]
      field_simp
      ring⟩) fun x hx n hn m ↦ ?_
    rcases n with _ | n
    unfold T naturalOperator
    simp [inputJet, ← neg_smul, jet_regularInverse_zero, hx]
    rw [hQ n m x hx, productFamily, jetProduct, sum_eq_zero, zero_div, mul_zero]
    exact fun ij hij ↦ sum_eq_zero fun kl _ ↦ by simp [ih.1 x hx ij.2 (by
      simp at hij
      omega)]
    have := weight_pos he n m
    rw [iteratedDerivWithin_coefficient (hx := x.2), div_le_iff₀ this]
    by_cases hn : n < k + 1
    simp only [hvan x x.2 n hn m, abs_zero]
    positivity
    rcases n with _ | n
    omega
    simp only [hQ n m x x.2, abs_mul, abs_neg, abs_div, abs_one, abs_two, abs_of_pos $ radialDivisor_pos one_le_two n]
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_left (div_le_div₀ ?_ (le_trans (jetProduct_le he ..) $ mul_le_mul_of_nonneg_left (weight_radial_shift he n m) ?_) ?_ $ show (k : ℝ) + 1 ≤ _ by
      unfold radialDivisor
      norm_cast
      nlinarith) ?_) $ by ring
    all_goals positivity
  simpa [T, naturalResolvent] using DFunLike.congr_fun ((Real.summable_pow_div_factorial $ 2560 * norm χ).of_norm_bounded fun k ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ (hpow k x).2).one_sub_mul_tsum_pow A
end AxisResolvent
-- === NavierStokes.NaturalAxisBridge ===
namespace NaturalAxisBridge
open AxisEvaluationAlgebra AxisOperators AxisEvaluation
variable (F : R2 → ℝ) (p : R2)
def partialY :=
  deriv (fun Y ↦ F (Y, p.2)) p.1
def partialEta :=
  deriv (fun η ↦ F (p.1, η)) p.2
def radialDifferential (r : ℕ) F p :=
  p.1 * iteratedDeriv 2 (fun Y ↦ F (Y, p.2)) p.1 + r * partialY F p
def inputValue {I ε} (A : AxisSpace I ε) : Rfn :=
  coefficient A 0
def RadiallyConstant {I ε} (A : AxisSpace I ε) :=
  ∀ n ≠ 0, ∀ η ∈ interval I, coefficient A n η = 0
variable {I} {ε : ℝ} (heq3 : 0 < ε)
theorem coefficient_product_constant
    A B (hA : RadiallyConstant A)
    n (hetaq2 : η ∈ interval I) :
    coefficient (product I heq3 A B) n η =
      coefficient A 0 η * coefficient B n η := by
  simp [RadiallyConstant, coefficient, product, jet_bilinearLift, productFamily, jetProduct, hetaq2] at hA ⊢
  apply Finset.sum_eq_single (0, n)
  aesop
  simp
variable (A : AxisSpace I ε) {p : R2} (hp : p ∈ strip I 20)
include heq3 hp
theorem partialY_profile :
    partialY (profile A) p = mixedSeries A 1 0 p := by
  simpa [partialY, mixedSeries_zero] using
    (mixedSeries_hasDerivAt heq3 A 0 0 hp.1 hp.2).1.deriv
theorem partialEta_profile :
    partialEta (profile A) p = mixedSeries A 0 1 p := by
  simpa [partialEta, mixedSeries_zero] using
    (mixedSeries_hasDerivAt heq3 A 0 0 hp.1 hp.2).2.deriv
theorem radialValue_eq :
    radialDifferential r (profile A) p = radialValue r A p := by
  rw [radialDifferential, partialY_profile heq3 A hp, ← mixedSeries_zero, iteratedDeriv_succ, iteratedDeriv_one, EventuallyEq.deriv_eq $ eventually_of_mem (isOpen_Ioo.mem_nhds hp.1) fun y hy ↦ (mixedSeries_hasDerivAt heq3 A 0 0 hy hp.2).1.deriv, (mixedSeries_hasDerivAt heq3 A 1 0 hp.1 hp.2).1.deriv]
  rfl
variable (hetaq2 : p.2 ∈ interval I) (B r) (hA : RadiallyConstant A)
include hetaq2 hA
omit heq3 in
theorem profile_const :
    profile A p = inputValue A p.2 := by
  rw [profile, tsum_eq_single 0]
  unfold inputValue
  simp
  aesop
theorem radialValue_const :
    radialValue r A p = 0 := by
  simp [radialValue_series heq3 hp, fun n ↦ hA (n + 1) n.succ_ne_zero _ hetaq2]
theorem radialValue_product :
    radialValue r (product I heq3 A B) p = inputValue A p.2 * radialValue r B p := by
  simp only [radialValue_series heq3 hp, ← tsum_mul_left]
  congr 1
  ext n
  rw [coefficient_product_constant heq3 A B hA (n + 1) hetaq2, inputValue]
  ring
end NaturalAxisBridge
end NavierStokes
end
