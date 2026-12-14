import PDE.Evolution.RadialPullback
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational

/-!
# Fourier analysis on the two-torus

A Diophantine lower bound, Fourier modes on `𝕋²` with rapidly decreasing series, the directional
torus inverse solving `v·∇u = f` for mean-zero smooth data, and periodization/square averages.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
open scoped BigOperators ContDiff Topology InnerProductSpace
noncomputable section
namespace NavierStokes
open Function MeasureTheory AddCircle Filter Set
-- === NavierStokes.DiophantineGraph ===
section
open Real
open Int hiding sqrt
section
variable (p q : ℤ)
def quadraticForm := (p : ℝ) + sqrt 2 * (q : ℝ)
theorem quadraticForm_ne_zero (hpq : p ≠ 0 ∨ q ≠ 0) :
    quadraticForm p q ≠ 0 := by
  by_cases hq : q = 0
  · simp_all [quadraticForm]
  exact ((irrational_sqrt_two.mul_intCast hq).intCast_add p).ne_zero
theorem quadraticForm_lower (h : p ≠ 0 ∨ q ≠ 0) :
    1 ≤ |quadraticForm p q| * (|(p : ℝ)| + 2 * |(q : ℝ)|) := by
  have hN : quadraticForm p q * quadraticForm p (-q) = ((p ^ 2 - 2 * q ^ 2 : ℤ) : ℝ) := by
    simp [quadraticForm]
    grind
  calc (1 : ℝ) ≤ |((p ^ 2 - 2 * q ^ 2 : ℤ) : ℝ)| := by
        exact_mod_cast one_le_abs fun h0 ↦ mul_ne_zero (quadraticForm_ne_zero p q h) (quadraticForm_ne_zero p (-q) (by omega)) (by simp_all)
    _ = |quadraticForm p q| * |quadraticForm p (-q)| := by grind
    _ ≤ _ := by
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, cast_neg, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]
      bound
end
end
abbrev Frequency := ℤ × ℤ
-- === NavierStokes.TorusInverse ===
namespace TorusInverse
open Complex Summable UnitAddTorus
open ContinuousLinearMap (fst opNorm_le_bound snd)
variable (k : Frequency)
def weight := 1 + |(k.1 : ℝ)| + |(k.2 : ℝ)|
theorem weight_pos : 0 < weight k := by
  unfold weight
  positivity
def Rapid (a : Frequency → ℂ) :=
  ∀ p, Summable fun k ↦ weight k ^ p * ‖a k‖
theorem Rapid.summable_norm {a} (ha : Rapid a) :
    Summable (‖a ·‖) := by
  simpa using ha 0
theorem Rapid.mul_linear {a b : Frequency → ℂ} (ha : Rapid a) C
    (hb : ∀ k, ‖b k‖ ≤ C * weight k) : Rapid fun k ↦ b k * a k := by
  intro p
  refine of_nonneg_of_le (fun k ↦ by have := weight_pos k
                                     positivity) (fun k ↦ ?_) $ (ha $ p + 1).mul_left C
  have := weight_pos k
  calc _ ≤ weight k ^ p * (C * weight k * ‖a k‖) := by rw [norm_mul]
                                                       bound
    _ = _ := by ring
def omega := 2 * Real.pi * I
def phase :=
  (((k.1 : ℝ) • fst ℝ ℝ ℝ) + (k.2 : ℝ) • snd ℝ ℝ ℝ).smulRight omega
abbrev Torus := UnitAddTorus (Fin 2)
def quotientPoint (z : Plane) : Torus := ![(z.1 : UnitAddCircle), (z.2 : UnitAddCircle)]
def torusMode : C(Torus, ℂ) := mFourier ((finTwoArrowEquiv ℤ).symm k)
section
variable (x : Plane)
def mode := torusMode k (quotientPoint x)
theorem phase_formula :
    phase k x = omega * ((k.1 : ℂ) * (x.1 : ℂ) + (k.2 : ℂ) * (x.2 : ℂ)) := by
  simp [phase, mul_comm]
theorem norm_mode : ‖mode k x‖ = 1 := by
  simp [mode, torusMode, mFourier, fourier_apply, Circle.norm_coe]
theorem mode_eq_exp : mode k x = exp (phase k x) := by
  simp [mode, quotientPoint, torusMode, mFourier, phase_formula, ← exp_add, omega]
  ring
theorem mode_hasFDerivAt : HasFDerivAt (mode k) (mode k x • phase k) x := by
  rw [mode_eq_exp, funext (mode_eq_exp k)]
  exact (phase k).hasFDerivAt.cexp

end
theorem mode_smooth : Sm (mode k) := by
  rw [funext (mode_eq_exp k)]
  exact contDiff_exp.comp (phase k).contDiff

theorem norm_phase_le : ‖phase k‖ ≤ ‖omega‖ * weight k := by
  unfold phase weight
  grw [ContinuousLinearMap.norm_smulRight_apply, norm_add_le, norm_smul, norm_smul,
    ContinuousLinearMap.norm_fst_le, ContinuousLinearMap.norm_snd_le]
  simp
  nlinarith [norm_nonneg omega]

def series (a : Frequency → ℂ) x := ∑' k, a k * mode k x
theorem fderiv_series_apply {a : Frequency → ℂ} (ha : Rapid a) x v :
    DifferentiableAt ℝ (series a) x ∧ fderiv ℝ (series a) x v = series (fun k ↦ phase k v * a k) x := by
  have hb k x : ‖(a k * mode k x) • phase k‖ ≤ ‖omega‖ * (weight k ^ 1 * ‖a k‖) := by
    simp [norm_smul, norm_mode]
    nlinarith [norm_phase_le k, norm_nonneg (a k)]
  have hs := (ha 1).mul_left ‖omega‖
  have h := hasFDerivAt_tsum (x₀ := (0 : Plane)) hs
    (fun k x ↦ by simpa only [mul_smul] using (mode_hasFDerivAt k x).const_mul (a k))
    hb (of_norm $ by simpa [norm_mode] using ha.summable_norm) x
  refine ⟨h.differentiableAt, h.fderiv ▸ ?_⟩
  exact ((ContinuousLinearMap.apply ℝ ℂ v).map_tsum (of_norm_bounded hs (hb · x))).trans
    (tsum_congr fun k ↦ by simp
                           ring)
theorem contDiff_series_nat (p : ℕ) {a} (ha : Rapid a) :
    ContDiff ℝ p $ series a := by
  have hd {a} (ha : Rapid a) : Differentiable ℝ (series a) := fun x ↦ (fderiv_series_apply ha x 0).1
  induction p generalizing a with
  | zero => exact contDiff_zero.mpr (hd ha).continuous
  | succ p ih =>
    rw [show ((p + 1 : ℕ) : WithTop ℕ∞) = (p : WithTop ℕ∞) + 1 by simp, contDiff_succ_iff_fderiv_apply]
    exact ⟨hd ha, by simp, fun v ↦ by simpa only [fun x ↦ (fderiv_series_apply ha x v).2] using ih (ha.mul_linear (‖omega‖ * ‖v‖) fun k ↦ ((phase k).le_opNorm v).trans (by nlinarith [norm_phase_le k, norm_nonneg v]))⟩
inductive Direction
  | radial
  | temporal
  deriving DecidableEq
def vector : Direction → Plane
  | .radial => (1, 1 - Real.sqrt 2)
  | .temporal => (Real.sqrt 2 - 1, 1)
def symbol : Direction → Frequency → ℝ
  | .radial, k => quadraticForm (k.1 + k.2) (-k.2)
  | .temporal, k => quadraticForm (k.2 - k.1) k.1
variable (d : Direction)
theorem symbol_formula k :
    symbol d k = (k.1 : ℝ) * (vector d).1 + (k.2 : ℝ) * (vector d).2 := by
  cases d <;> simp [symbol, vector, quadraticForm] <;> ring
theorem symbol_ne_zero {k} (hk : k ≠ 0) : symbol d k ≠ 0 := by
  have h : k.1 ≠ 0 ∨ k.2 ≠ 0 := by contrapose! hk
                                   aesop
  cases d <;> exact quadraticForm_ne_zero _ _ (by omega)
theorem omega_ne_zero : omega ≠ 0 := by simp [omega]
def multiplier k := (omega * (symbol d k : ℂ))⁻¹
def inverseCoeff (a : Frequency → ℂ) k :=
  multiplier d k * a k
@[simp] theorem symbol_zero : symbol d 0 = 0 := by
  cases d <;> simp [symbol, quadraticForm]
theorem norm_multiplier_le k :
    ‖multiplier d k‖ ≤ 6 * ‖omega⁻¹‖ * weight k := by
  have hw := weight_pos k
  by_cases hk : k = 0
  · simp_all [multiplier]
  have h : k.1 ≠ 0 ∨ k.2 ≠ 0 := by contrapose! hk
                                   aesop
  rw [multiplier, mul_inv, norm_mul, mul_comm 6, mul_assoc]
  gcongr
  rw [norm_inv, inv_le_iff_one_le_mul₀' (norm_pos_iff.2 (ofReal_ne_zero.2 (symbol_ne_zero d hk))), norm_real, Real.norm_eq_abs]
  cases d <;> refine (quadraticForm_lower _ _ (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) <;> push_cast [weight, abs_neg] <;> linarith [abs_add_le (k.1 : ℝ) k.2, abs_sub (k.2 : ℝ) k.1, abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
theorem Rapid.inverseCoeff {a} (ha : Rapid a) d :
    Rapid $ inverseCoeff d a := ha.mul_linear (6 * ‖omega⁻¹‖) $ norm_multiplier_le d
def directionalInverse a :=
  series $ inverseCoeff d a
local instance : MeasureSpace UnitAddCircle := ⟨haarAddCircle⟩
def torusMeasure : Measure Torus := volume
instance : IsProbabilityMeasure torusMeasure := by
  change IsProbabilityMeasure (Measure.pi fun _ : Fin 2 ↦ (haarAddCircle : Measure UnitAddCircle))
  infer_instance
theorem directionalInverse_periodic a
    x (m n : ℤ) :
    directionalInverse d a (x.1 + m, x.2 + n) = directionalInverse d a x :=
  by simp [directionalInverse, series, mode, quotientPoint]
end TorusInverse
namespace TorusAverages
open TorusInverse MeasureTheory.Measure
export TorusInverse (quotientPoint)
theorem quotientPoint_openQuotient : IsOpenQuotientMap quotientPoint :=
  (Homeomorph.finTwoArrow (X := UnitAddCircle)).symm.isOpenQuotientMap.comp $
    (QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ))).prodMap
      QuotientAddGroup.isOpenQuotientMap_mk

theorem torusEq_iff_quotientPoint_eq {x y : Plane} :
    SlotGeometry.torusEq x y ↔ quotientPoint x = quotientPoint y := by
  simp [SlotGeometry.torusEq, SlotGeometry.lattice, quotientPoint, QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]

def fundamentalSquare : Set Plane := Ico 0 1 ×ˢ Ico 0 1

theorem fundamentalSquare_measurable : MeasurableSet fundamentalSquare :=
  measurableSet_Ico.prod measurableSet_Ico

theorem fundamentalSquare_subset : fundamentalSquare ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
  prod_mono Ico_subset_Icc_self Ico_subset_Icc_self
section
open Int Prod
export SlotGeometry (latticePoint)
theorem latticeTranslate_unique (hs : InjOn quotientPoint s) {z k l} (hk : latticePoint k + z ∈ s) (hl : latticePoint l + z ∈ s) : k = l := by
  simpa [latticePoint, Prod.ext_iff] using add_right_cancel (hs hk hl (by simp [quotientPoint, latticePoint, QuotientAddGroup.eq_iff_sub_mem, ← cast_sub]))
scoped instance latticeAddAction : AddAction Frequency Plane :=
  AddAction.compHom Plane latticePoint
scoped instance : MeasurableVAdd Frequency Plane where
  measurable_const_vadd _ := measurable_const.add measurable_id
  measurable_vadd_const _ := measurable_of_countable _
scoped instance : VAddInvariantMeasure Frequency Plane (volume : Measure Plane) where
  measure_preimage_vadd k s _ :=
    measure_preimage_add (volume : Measure Plane) (latticePoint k) s
theorem fundamentalSquare_isAddFundamentalDomain :
    IsAddFundamentalDomain Frequency fundamentalSquare (volume : Measure Plane) := by
  apply IsAddFundamentalDomain.mk'
    fundamentalSquare_measurable.nullMeasurableSet
  intro z
  have h (x : ℝ) : ∃! k : ℤ, (k : ℝ) + x ∈ Ico 0 1 := by
    simpa [add_comm] using existsUnique_add_zsmul_mem_Ico (zero_lt_one : (0 : ℝ) < 1) x 0
  obtain ⟨i, hi, ui⟩ := h z.1
  obtain ⟨j, hj, uj⟩ := h z.2
  exact ⟨(i, j), ⟨hi, hj⟩, fun k hk ↦ Prod.ext (ui _ hk.1) (uj _ hk.2)⟩
end
open scoped TorusAverages

scoped instance : IsProbabilityMeasure (volume.restrict fundamentalSquare) where
  measure_univ := by simp [fundamentalSquare, volume_eq_prod]

def squareAverage [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Plane → V) : V := ∫ z in fundamentalSquare, f z

@[simp] theorem squareAverage_const [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (v : V) : squareAverage (fun _ ↦ v) = v :=
  by simp [squareAverage]
section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem squareIntegrable {f : Plane → V} (hf : Continuous f) :
    IntegrableOn f fundamentalSquare :=
  (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    fundamentalSquare_subset

theorem quotientPoint_measurePreserving :
    MeasurePreserving quotientPoint (volume.restrict fundamentalSquare) torusMeasure := by
  have h := (UnitAddCircle.measurePreserving_mk 0).prod
    (UnitAddCircle.measurePreserving_mk 0)
  simp [volume_eq_smul_haarAddCircle, ← restrict_Ico_eq_restrict_Ioc, prod_restrict] at h
  exact (measurePreserving_finTwoArrow (haarAddCircle : Measure UnitAddCircle)).symm.comp h

theorem integral_torus_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {φ : α → Torus} (h : MeasurePreserving φ μ torusMeasure) (f : C(Torus, V)) :
    (∫ z, f (φ z) ∂μ) = ∫ z, f z ∂torusMeasure := by
  rw [← h.map_eq, integral_map h.measurable.aemeasurable f.continuous.aestronglyMeasurable]

theorem squareAverage_torusLift (f : C(Torus, V)) :
    squareAverage (f ∘ quotientPoint) = ∫ z, f z ∂torusMeasure :=
  integral_torus_comp quotientPoint_measurePreserving f
end

theorem squareAverage_series {a : Frequency → ℂ} (ha : Rapid a) :
    squareAverage (series a) = a 0 := by
  open TorusInverse UnitAddTorus Summable in
  have h k : (∫ z in fundamentalSquare, mode k z) = if k = 0 then 1 else 0 := by
    change squareAverage _ = _
    rw [show mode k = torusMode k ∘ quotientPoint from rfl, squareAverage_torusLift]
    simpa [torusMode, ContinuousMap.inner_toLp, mFourier_zero, eq_comm, Prod.ext_iff] using!
      (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin 2))) 0 ((finTwoArrowEquiv ℤ).symm k)
  unfold squareAverage series
  rw [← integral_tsum_of_summable_integral_norm
    (fun k ↦ squareIntegrable (continuous_const.fun_mul (mode_smooth k).continuous))
    (by simpa [norm_mode] using ha.summable_norm)]
  simp [integral_const_mul, h]
end TorusAverages

-- === NavierStokes.SmoothFourierData ===
namespace SmoothFourierData
open TorusInverse Complex UnitAddTorus TorusAverages
open scoped Interval TorusAverages
open Summable
variable {C : ℝ} (k : Frequency) (p : ℕ)
def UnitPeriodic {V : Type*} (f : Plane → V) :=
  ∀ z, ∀ k : Frequency, f (z + latticePoint k) = f z
section
variable (v : Plane) (f : Plane → ℂ)
abbrev dirDiff := (fderiv ℝ f · v)
def kernel := mode (-k)
def coefficient (k : Frequency) := squareAverage (kernel k * f)
end
theorem kernel_smooth : Sm (kernel k) := mode_smooth (-k)
theorem coefficient_norm_le {f : Plane → ℂ} {k}
    (hb : ∀ z ∈ fundamentalSquare, ‖f z‖ ≤ C) :
    ‖coefficient f k‖ ≤ C := by
  simpa [coefficient, squareAverage] using
    norm_integral_le_of_norm_le_const (μ := volume.restrict fundamentalSquare)
      (ae_restrict_of_forall_mem fundamentalSquare_measurable fun z hz ↦ by
        simpa [kernel, norm_mode] using hb z hz :
        ∀ᵐ z ∂volume.restrict fundamentalSquare, ‖kernel k z * f z‖ ≤ C)
theorem squareAverage_translate [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Plane → V} (hp : UnitPeriodic f) Y :
    squareAverage (f $ · + Y) = squareAverage f := by
  unfold squareAverage
  rw [← (measurePreserving_add_right volume Y).setIntegral_image_emb
    (MeasurableEquiv.addRight Y).measurableEmbedding]
  exact (fundamentalSquare_isAddFundamentalDomain.image_of_equiv (.addRight Y)
    (measurePreserving_add_right volume (-Y)).quasiMeasurePreserving
    (Equiv.refl _) fun _ _ ↦ add_assoc ..).setIntegral_eq
      fundamentalSquare_isAddFundamentalDomain fun k z ↦
        show f (latticePoint k + z) = f z by simpa [add_comm] using hp z k

section
variable {f : Plane → ℂ}
theorem coefficient_directional (hf : Sm f) (hp : UnitPeriodic f) (v : Plane) k :
    coefficient (dirDiff v f) k = phase k v * coefficient f k := by
  let g := kernel k * f
  have hk := kernel_smooth k
  have hg := hk.mul hf
  have hn : phase (-k) v = -phase k v := by simp [phase_formula]
                                            ring
  have hg' z : HasDerivAt (fun t : ℝ ↦ g (z + t • v))
      (kernel k z * dirDiff v f z - phase k v * g z) 0 := (((mode_hasFDerivAt (-k) _).mul (hf.diff _).hasFDerivAt).comp_hasDerivAt 0 (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z)).congr_deriv
      (by simp [g, kernel, hn]
          ring)
  have hz := (SmoothParameterIntegral.hasDerivAt_setIntegral
    (F := fun t z ↦ g (z + t • v)) isOpen_univ (isCompact_Icc.prod isCompact_Icc)
    fundamentalSquare_measurable fundamentalSquare_subset
    (fun _ _ _ _ ↦ (hg.comp (contDiff_snd.add $ contDiff_fst.smul contDiff_const)).contDiffAt)
    trivial (fun z _ ↦ hg' z)).unique $
    (hasDerivAt_const 0 $ squareAverage g).congr_of_eventuallyEq $
      .of_forall fun t ↦ squareAverage_translate (fun z i ↦ by
        change kernel k (z + latticePoint i) * f (z + latticePoint i) = kernel k z * f z
        rw [hp z i]
        simp [kernel, mode, quotientPoint, latticePoint]) (t • v)
  simp [g] at hz
  rw [integral_sub (squareIntegrable (hk.continuous.fun_mul $
    (hf.continuous_fderiv nofun).clm_apply (continuous_const (y := v)))) (squareIntegrable $
      hg.continuous.const_mul (phase k v)), integral_const_mul] at hz
  exact sub_eq_zero.mp hz
open Prod Int Real in
theorem coefficient_polynomial_bound {f : Plane → ℂ} (hf : Sm f)
    (hp : UnitPeriodic f) (p : ℕ) {C : ℝ}
    (hb : ∀ z ∈ fundamentalSquare, ‖f z‖ ≤ C ∧ ‖jDeriv p f z‖ ≤ C) k :
    weight k ^ p * ‖coefficient f k‖ ≤ 3 ^ p * C := by
  by_cases hk : k = 0
  · subst k
    simp [weight]
    exact (coefficient_norm_le fun z hz ↦ (hb z hz).1).trans $
      le_mul_of_one_le_left ((norm_nonneg _).trans (hb 0 (by simp [fundamentalSquare])).1) (one_le_pow₀ (by norm_num))
  obtain ⟨v, hv, hw⟩ := (show ∃ v : Plane, ‖v‖ ≤ 1 ∧ weight k ≤ 3 * ‖phase k v‖ by
    have homega : 1 ≤ ‖omega‖ := by
      simp [omega, abs_of_pos pi_pos]
      linarith [two_le_pi]
    have hd (a b : ℤ) (hab : |(b : ℝ)| ≤ |(a : ℝ)|) (ha : a ≠ 0) :
        1 + |(a : ℝ)| + |(b : ℝ)| ≤ 3 * ‖omega * (a : ℂ)‖ := by
      have ha' : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast one_le_abs ha
      rw [norm_mul, norm_intCast]
      nlinarith
    rcases le_total |(k.2 : ℝ)| |(k.1 : ℝ)| with h | h
    · exact ⟨(1,0), by simp, by simpa [weight, phase_formula] using hd _ _ h (by aesop)⟩
    · exact ⟨(0,1), by simp, by simpa [weight, phase_formula, add_right_comm] using hd _ _ h (by aesop)⟩)
  let jet n x := jDeriv n f x fun _ ↦ v
  have he n : coefficient (jet n) k = phase k v ^ n * coefficient f k := by
    induction n with
    | zero => aesop
    | succ n ih =>
      have hs := hf.iteratedFDeriv_right (m := ∞) (i := n) (by simp)
      have hs' : Sm (jet n) := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ Plane) ℂ fun _ ↦ v).contDiff.comp hs
      rw [show jet (n + 1) = dirDiff v (jet n) from funext fun x ↦
          (hs.diff x).iteratedFDeriv_succ_apply_left' (m := fun _ ↦ v),
        coefficient_directional hs' (fun z i ↦ by
          simpa only [iteratedFDeriv_comp_add_right] using
            congrArg (fun g ↦ jDeriv n g z (fun _ ↦ v)) (funext fun y ↦ hp y i)),
        ih, pow_succ', mul_assoc]
  calc
    _ ≤ (3 * ‖phase k v‖) ^ p * ‖coefficient f k‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos k).le hw p) (norm_nonneg _)
    _ = 3 ^ p * ‖coefficient (jet p) k‖ := by
      rw [he, norm_mul, norm_pow, mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (coefficient_norm_le fun z hz ↦
      ((jDeriv p f z).le_opNorm _).trans (by
        simpa using (mul_le_of_le_one_right (norm_nonneg (jDeriv p f z))
          (pow_le_one₀ (norm_nonneg v) hv)).trans (hb z hz).2)) (by positivity)

theorem summable_weight_inv_four : Summable (fun k : Frequency ↦ (weight k ^ 4)⁻¹) := by
  have h : Summable (fun n : ℤ ↦ ((1 + |(n : ℝ)|) ^ 2)⁻¹) := by
    apply of_nat_of_neg <;> simpa [add_comm] using (by
      simpa using (summable_nat_add_iff 1).mpr $ Real.summable_one_div_nat_pow.mpr $ by decide)
  refine (h.mul_of_nonneg h (fun _ ↦ by positivity) fun _ ↦ by positivity).of_nonneg_of_le
    (fun k ↦ inv_nonneg.mpr $ pow_nonneg (weight_pos k).le _) fun k ↦ ?_
  rw [← mul_inv, ← mul_pow, show weight k ^ 4 = (weight k ^ 2) ^ 2 by ring]
  gcongr
  unfold weight
  nlinarith [abs_nonneg (k.1 : ℝ), abs_nonneg (k.2 : ℝ)]
theorem rapid_coefficient (hf : Sm f) (hp : UnitPeriodic f) :
    Rapid $ coefficient f := by
  intro p
  obtain ⟨M, _, hM⟩ := PhaseJetBounds.compact_jet_bound isOpen_univ hf.contDiffOn
    (isCompact_Icc.prod isCompact_Icc) (subset_univ _) (p + 4)
  refine of_nonneg_of_le (fun k ↦ mul_nonneg (pow_nonneg (weight_pos k).le _) $ norm_nonneg _)
    (fun k ↦ (le_div_iff₀ $ pow_pos (weight_pos k) 4).mpr ?_)
    (summable_weight_inv_four.mul_left $ 3 ^ (p + 4) * M)
  rw [mul_right_comm, ← pow_add]
  exact coefficient_polynomial_bound hf hp _ (fun z hz ↦
    ⟨hM.norm_le (fundamentalSquare_subset hz), hM z (fundamentalSquare_subset hz) _ le_rfl⟩) k
end
section
variable {V : Type*} [TopologicalSpace V] (f : Plane → V) (hp : UnitPeriodic f)
include hp in
theorem factors_through_torus : FactorsThrough f quotientPoint := by
  intro x y h
  obtain ⟨k, hk⟩ := SlotGeometry.torusEq_iff_exists_latticePoint.mp (torusEq_iff_quotientPoint_eq.mpr h)
  exact (congrArg f (sub_eq_iff_eq_add'.mp hk.symm)).trans (hp ..)

include hp in
def descendContinuous (hf : Continuous f) : C(Torus, V) :=
  Topology.IsQuotientMap.lift (f := ⟨quotientPoint, quotientPoint_openQuotient.continuous⟩) quotientPoint_openQuotient.isQuotientMap
    ⟨f, hf⟩ (factors_through_torus f hp)

theorem torusLift_descendContinuous (hf : Continuous f) :
    descendContinuous f hp hf ∘ quotientPoint = f :=
  congrArg DFunLike.coe (Topology.IsQuotientMap.lift_comp quotientPoint_openQuotient.isQuotientMap
    (⟨f, hf⟩ : C(Plane, V)) (factors_through_torus f hp))
end
theorem series_coefficient {f} (hf : Sm f)
    (hp : UnitPeriodic f) x : series (coefficient f) x = f x := by
  let g := descendContinuous f hp hf.continuous
  have he := torusLift_descendContinuous f hp hf.continuous
  have hc (k : Fin 2 → ℤ) : mFourierCoeff g k = coefficient f (k 0, k 1) := by
    rw [← he, mFourierCoeff]
    exact (squareAverage_torusLift (torusMode (-(k 0, k 1)) * g)).symm
  rw [← congrFun he x]
  apply HasSum.tsum_eq
  apply (finTwoArrowEquiv ℤ).hasSum_iff.mp
  refine (hasSum_mFourier_series_apply_of_summable (f := g)
    (funext hc ▸ (of_norm (rapid_coefficient hf hp).summable_norm).comp_injective
      (finTwoArrowEquiv ℤ).injective) (quotientPoint x)).congr_fun fun k ↦ ?_
  aesop
theorem coefficient_zero_eq_integral f :
    coefficient f 0 = squareAverage f := by
  simp [coefficient, squareAverage, kernel, mode, torusMode, mFourier]
theorem inverse_solves_smooth_periodic d {f}
    (hf : Sm f) (hp : UnitPeriodic f)
    (hmean : squareAverage f = 0) x :
    fderiv ℝ (directionalInverse d $ coefficient f) x (vector d) = f x := by
  rw [← series_coefficient hf hp x, directionalInverse, (fderiv_series_apply ((rapid_coefficient hf hp).inverseCoeff d) x _).2]
  refine tsum_congr fun k ↦ congrArg (· * mode k x) ?_
  dsimp only
  rw [phase_formula, show (k.1 : ℂ) * ((vector d).1 : ℂ) + (k.2 : ℂ) * ((vector d).2 : ℂ) = symbol d k by exact_mod_cast (symbol_formula d k).symm, inverseCoeff, multiplier]
  by_cases hk : k = 0
  · simp_all [coefficient_zero_eq_integral]
  · exact mul_inv_cancel_left₀ (mul_ne_zero omega_ne_zero (ofReal_ne_zero.2 (symbol_ne_zero d hk))) _
end SmoothFourierData
-- === NavierStokes.TorusAverages ===
section
open scoped Interval TorusAverages
namespace TorusAverages
open TorusInverse Real
open Int (le_ceil)
open LinearMap (det)
open Measure (IsAddHaarMeasure map_linearMap_addHaar_eq_smul_addHaar)
open Module.Basis (finTwoProd)
open Prod (fst_add smul_fst smul_snd snd_add)
open SmoothLoop (angularMean)
variable (z : Plane)
local instance : IsAddHaarMeasure torusMeasure := by
  change IsAddHaarMeasure (Measure.pi fun _ : Fin 2 ↦ (haarAddCircle : Measure UnitAddCircle))
  infer_instance
def slotLinearMap (vr vt : Plane) :=
  Matrix.toLin (finTwoProd ℝ) (finTwoProd ℝ)
    !![vr.1, vt.1; vr.2, vt.2]
section
variable (vr vt : Plane)
theorem det_slotLinearMap :
    det (slotLinearMap vr vt) = vr.1 * vt.2 - vr.2 * vt.1 := by
  simp [slotLinearMap, mul_comm]
section
variable {vr vt} (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
def slotChart
 :=
  ((slotLinearMap vr vt).equivOfDetNeZero $ (det_slotLinearMap vr vt).trans_ne hdet).toContinuousLinearEquiv
theorem slotChart_apply z :
    slotChart hdet z = z.1 • vr + z.2 • vt := show slotLinearMap vr vt z = z.1 • vr + z.2 • vt by
        rw [slotLinearMap, Matrix.toLin_finTwoProd_apply]
        ext <;> simp [fst_add, snd_add, smul_fst, smul_snd, smul_eq_mul] <;> ring
theorem det_slotChart :
    det (slotChart hdet : Plane →ₗ[ℝ] Plane) =
      vr.1 * vt.2 - vr.2 * vt.1 := det_slotLinearMap vr vt
end
end
variable {V : Type*} (k : Frequency)
variable {s} (ci r0 : ℝ)
def periodize [NormedAddCommGroup V] (f : Plane → V)
    (z : Plane) : V := ∑' k : Frequency, f (latticePoint k + z)
theorem finite_translates_on_ball [Zero V] {f : Plane → V}
    (hf : HasCompactSupport f) R :
    ∃ s : Finset Frequency, ∀ z, ‖z‖ ≤ R →
      ∀ k : Frequency, k ∉ s → f (latticePoint k + z) = 0 := by
  classical
  have he :=
    Int.isClosedEmbedding_coe_real.prodMap Int.isClosedEmbedding_coe_real
  let S := (he.isCompact_preimage ((hf.isCompact.prod (isCompact_closedBall 0 R)).image
    (continuous_fst.sub continuous_snd))).finite_of_discrete
  refine ⟨S.toFinset, fun z hz k hk ↦ by_contra fun hn ↦ hk (S.mem_toFinset.mpr ?_)⟩
  exact ⟨(latticePoint k + z, z), ⟨subset_tsupport f hn, by simp_all⟩, add_sub_cancel_right ..⟩
section
variable [NormedAddCommGroup V]
theorem periodize_continuous {f : Plane → V}
    (hf : Continuous f) (hcf : HasCompactSupport f) : Continuous $ periodize f := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  obtain ⟨s, hs⟩ := finite_translates_on_ball hcf $ ‖z‖ + 1
  exact (continuous_finsetSum s fun k _ ↦ hf.comp $ continuous_const.add continuous_id).continuousAt.congr_of_eventuallyEq $ (Tendsto.eventually_lt_const (lt_add_one _) continuous_norm.continuousAt).mono fun w hw ↦ tsum_eq_sum $ hs w hw.le
theorem periodize_mul_of_injective_support (hs : InjOn quotientPoint s)
    {f g : Plane → ℝ} (hf : support f ⊆ s) (hg : support g ⊆ s)
    z : periodize f z * periodize g z = periodize (fun w ↦ f w * g w) z := by
  by_cases h : ∃ k, f (latticePoint k + z) ≠ 0
  · obtain ⟨k, hk⟩ := h
    have e {g : Plane → ℝ} (hg : support g ⊆ s) : periodize g z = g (latticePoint k + z) :=
      tsum_eq_single k fun l hl ↦ by_contra fun hne ↦ hl $ latticeTranslate_unique hs (hg hne) (hf hk)
    simp_all
  simp_all [periodize]
end
def nativeField (L : EquivR Plane Plane) center
    (f : Plane → V) z := f $ L.symm $ z - center
theorem nativeField_continuous [TopologicalSpace V]
    L center {f : Plane → V} (hf : Continuous f) :
    Continuous (nativeField L center f) :=
  hf.comp $ L.symm.continuous.comp $ continuous_id.sub continuous_const
theorem nativeField_hasCompactSupport [Zero V]
    L center {f : Plane → V} (hf : HasCompactSupport f) :
    HasCompactSupport (nativeField L center f) := (hf.comp_homeomorph L.symm.toHomeomorph).comp_homeomorph
    (Homeomorph.subRight center)
open LinearEquiv in
theorem integral_nativeField [NormedAddCommGroup V] [NormedSpace ℝ V]
    L center (f : Plane → V) :
    (∫ z, nativeField L center f z) =
      |det (L : Plane →ₗ[ℝ] Plane)| • ∫ z, f z := by
  unfold nativeField
  rw [integral_sub_right_eq_self (f $ L.symm ·) center]
  change (∫ x, f (L.symm.toHomeomorph.toMeasurableEquiv x)) = _
  rw [← integral_map_equiv L.symm.toHomeomorph.toMeasurableEquiv f]
  have hmap :=
    map_linearMap_addHaar_eq_smul_addHaar (volume : Measure Plane)
      (isUnit_det' L.symm.toLinearEquiv).ne_zero
  simp_all [det_coe_symm]
section
variable {ci} (hci : ci ≠ 0)
def transverseChart :=
  slotChart (vr := (1, 0)) (vt := (0, ci)) $ by simp_all
theorem transverseChart_apply :
    transverseChart hci z = (z.1, ci * z.2) := by
  rw [transverseChart, slotChart_apply]
  ext <;> simp [mul_comm]
theorem transverseChart_symm_apply :
    (transverseChart hci).symm z = (z.1, z.2 / ci) := by
  apply (transverseChart hci).injective
  simp [transverseChart_apply, mul_div_cancel₀ _ hci]
end
def transverseStretch (f : Plane → V) (z : Plane) :=
  f (z.1, (z.2 + r0) / ci)
variable {ci} (hci : ci ≠ 0) in
theorem transverseStretch_eq_nativeField (f : Plane → V) :
    transverseStretch ci r0 f = nativeField (transverseChart hci) (0, -r0) f := by
  funext z
  simp [transverseStretch, nativeField, transverseChart_symm_apply]
end TorusAverages
end
