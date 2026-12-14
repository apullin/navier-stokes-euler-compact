import NavierStokes.ProfileHistories
import PDE.JetAlgebra.HolomorphicFamily
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Analysis.PSeries

/-!
# The slow Borel base

Similarity-coordinate charts with homogeneous jet bounds, the radial flux residual, the slow
expansion in powers `q^(b+2nh)` with its Navier–Stokes residual, and the Borel-summed slow base
velocity, pressure and stresses.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter Function MeasureTheory Set ProblemStatement AxisymmetricFields Metric SmoothCutoffs
-- === NavierStokes.PhysicalCoordinateBounds ===
namespace PhysicalCoordinateBounds
open ContinuousLinearMap (snd fst id opNorm_le_bound)
open SimilarityCoordinates Real
variable {r : ℝ}
def D (a : ℝ) := (1 - a) / 2
def positiveTime : Set SlowPoint := {p | 0 < p.1}
def slowPositiveTime : Set SlowPoint := {p | 0 < p.2.1}
variable (a : ℝ)
section
variable (p : SlowPoint)
def qCoord := coordinateQ a p.2
def inverseCoordinates : SlowPoint := (qCoord a p, (p.1, p.2.2))
end
theorem positiveTime_isOpen : IsOpen positiveTime :=
  isOpen_lt continuous_const continuous_fst
theorem slowPositiveTime_isOpen : IsOpen slowPositiveTime :=
  isOpen_lt continuous_const continuous_snd.fst
variable {p : SlowPoint}
section
variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1) (hp : p ∈ slowPositiveTime)
include ha ha1 hp
theorem qCoord_pos : 0 < qCoord a p :=
  (coordinateQ_spec ha ha1 hp).1
theorem qCoord_contDiffAt : SmAt (qCoord a) p :=
  (coordinateQ_smooth ha ha1 hp).comp p
    $ by fun_prop
end
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {g : SlowPoint → V}
def dilation (a r : ℝ) : LinR SlowPoint SlowPoint :=
  (r • id ℝ ℝ).prodMap ((r • id ℝ ℝ).prodMap (r ^ D a • id ℝ ℝ))
@[simp] theorem dilation_apply a r p :
    dilation a r p = (r * p.1, (r * p.2.1, r ^ D a * p.2.2)) := rfl
section
variable (p)
def etaCoord := p.2.2 / qCoord a p ^ D a
def xCoord := p.1 / qCoord a p
end
theorem pullback_contDiffOn {a} (ha : 0 < a) (ha1 : a < 1)
 (hg : SmOn g positiveTime) :
    SmOn (g ∘ inverseCoordinates a) slowPositiveTime := fun p hp ↦
  ((hg.contDiffAt_open positiveTime_isOpen
    $ qCoord_pos ha ha1 hp).comp p
      $ (qCoord_contDiffAt ha ha1 hp).prodMk $ contDiffAt_fst.prodMk contDiffAt_snd.snd).contDiffWithinAt
open PositiveRepresentatives in
/-- The stable branch of the inverse chart supplies jets through the zero-time wall. -/
theorem inverse_comp_jet_bound {a qlo qhi rlo rhi : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hqlo : 0 < qlo) (hg : SmOn g positiveTime) m :
    ∃ C ≥ 1, ∀ p ∈ slowPositiveTime, qCoord a p ∈ Icc qlo qhi → p.1 ∈ Icc rlo rhi →
      ∀ j ≤ m, ‖jDeriv j (g ∘ inverseCoordinates a) p‖ ≤ C := by
  let U : Set SlowPoint := Prod.snd ⁻¹' stableTarget a
  let B := Icc qlo qhi ×ˢ Icc rlo rhi ×ˢ Icc (-1 : ℝ) 1
  let ψ (y : SlowPoint) : SlowPoint := (y.2.1, forwardMap a (y.1, y.2.2 * y.1 ^ D a))
  have hψ : ∀ y ∈ B, ψ y ∈ U := by
    rintro y ⟨hy, _, he⟩
    have hq := hqlo.trans_le hy.1
    have hP : (y.1 ^ D a) ^ 2 * y.1 ^ a = y.1 := by
      rw [← rpow_mul_natCast hq.le, ← rpow_add hq]
      simp [D]
    refine ⟨_, ⟨hq, scalarSlope_pos_of_nonneg ha.le ha1 hq ?_⟩, rfl⟩
    simp only [forwardScalar, mul_pow, mul_assoc, hP]
    nlinarith [mul_nonneg hq.le (sub_nonneg.2 $ (sq_le_one_iff_abs_le_one _).2 $ abs_le.2 he)]
  obtain ⟨C, hC, hb⟩ := JetBounds.compact_jet_bound ((stableTarget_open a).preimage continuous_snd)
    (g := g ∘ inverseCoordinates a) (fun p hp ↦
      ((hg.contDiffAt_open positiveTime_isOpen (stableInverse_spec hp).1.1).comp p
        (((stableInverse_smoothAt ha.le ha1.le hp).fst.comp p contDiffAt_snd).prodMk
          (contDiffAt_fst.prodMk contDiffAt_snd.snd))).contDiffWithinAt)
    ((isCompact_Icc.prod $ isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      (f := ψ) (fun y hy ↦
        (contDiffAt_snd.fst.prodMk ((forwardMap_smooth a (hqlo.trans_le hy.1.1)).comp y
          (contDiffAt_fst.prodMk $ contDiffAt_snd.snd.mul (contDiffAt_fst.rpow_const_of_ne
            (hqlo.trans_le hy.1.1).ne')))).continuousAt.continuousWithinAt))
    (image_subset_iff.mpr hψ) m
  refine ⟨C, hC, fun p hp hq hr j hj ↦ ?_⟩
  let y : SlowPoint := (qCoord a p, p.1, etaCoord a p)
  have hq0 := qCoord_pos ha ha1 hp
  have hz : y.2.2 * y.1 ^ D a = p.2.2 :=
    div_mul_cancel₀ _ (rpow_pos_of_pos hq0 _).ne'
  have hi : p ∈ ψ '' B := ⟨y, ⟨hq, hr, (abs_le.1 (coordinateEta_abs_lt_one ha ha1 hp).le)⟩,
    by
      change (p.1, forwardMap a (qCoord a p, y.2.2 * y.1 ^ D a)) = p
      rw [hz]
      exact Prod.ext rfl (Prod.ext (coordinateQ_spec ha ha1 hp).2 rfl)⟩
  exact hb p hi j hj

theorem homogeneous_derivative_bound {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
 (hg : SmOn g positiveTime)
    (hhom : ∀ r > 0, ∀ y ∈ positiveTime, g (dilation a r y) = r ^ b • g y)
    lo hi n :
    ∃ C, 0 < C ∧ ∀ p ∈ slowPositiveTime, qCoord a p ≤ 1 → xCoord a p ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ n (g ∘ inverseCoordinates a) p‖ ≤ C * qCoord a p ^ (b - n) := by
  have hid {r p} (hr : 0 < r) (hp : p ∈ slowPositiveTime) : inverseCoordinates a (dilation a r p) = dilation a r (inverseCoordinates a p) := by
    have hq := coordinateQ_spec ha ha1 hp
    refine Prod.ext (eq_coordinateQ ha ha1 (mul_pos hr hp) (mul_pos hr hq.1) ?_).symm rfl
    have : (r ^ D a) ^ 2 * r ^ a = r := by
      rw [← rpow_mul_natCast hr.le, ← rpow_add hr]
      simp [D]
    simp only [forwardScalar, dilation_apply] at *
    rw [mul_rpow hr.le hq.1.le, mul_pow]
    linear_combination r * hq.2 - p.2.2 ^ 2 * coordinateQ a p.2 ^ a * this
  let F := g ∘ inverseCoordinates a
  have hF := pullback_contDiffOn ha ha1 hg
  obtain ⟨K, hK, hbound⟩ := inverse_comp_jet_bound ha ha1 (qlo := 1) (qhi := 1)
    (rlo := lo) (rhi := hi) zero_lt_one hg n
  refine ⟨K, zero_lt_one.trans_le hK, ?_⟩
  intro p hp hqb hx
  let q := qCoord a p
  let L := dilation a q⁻¹
  have hq := qCoord_pos ha ha1 hp
  have hq' : 0 ≤ q⁻¹ := inv_nonneg.mpr hq.le
  have hL : ‖L‖ ≤ q⁻¹ := by
    have h₁ : (q⁻¹ : ℝ) ^ D a ≤ q⁻¹ := by
      conv_rhs => rw [← rpow_one q⁻¹]
      exact rpow_le_rpow_of_exponent_le ((one_le_inv₀ hq).2 hqb) (by unfold D; linarith)
    apply opNorm_le_bound _ hq'
    simp [L, abs_of_nonneg, hq', rpow_nonneg]
    bound
  let q0 := inv_pos.mpr hq
  have hLp : L p ∈ slowPositiveTime := mul_pos q0 hp
  rw [((show F =ᶠ[𝓝 p] fun y ↦ q ^ b • (F ∘ L) y by
      filter_upwards [slowPositiveTime_isOpen.mem_nhds hp] with y hy
      have := hhom q hq (inverseCoordinates a $ L y) $ qCoord_pos ha ha1 $ mul_pos q0 hy
      rwa [← hid hq $ mul_pos q0 hy, show dilation a q (L y) = y by
        ext
        all_goals simp [L, q, inv_rpow hq.le, ne_of_gt hq, ne_of_gt $ rpow_pos_of_pos hq $ D a]] at this).iteratedFDeriv ℝ n).self_of_nhds,
    JetBounds.norm_const_smul_jet ((hF.contDiffAt_open slowPositiveTime_isOpen hLp).comp p L.contDiff.contDiffAt),
    norm_of_nonneg $ by positivity]
  calc
    _ ≤ q ^ b * (‖iteratedFDeriv ℝ n F (L p)‖ * ‖L‖ ^ n) :=
      mul_le_mul_of_nonneg_left (JetBounds.linear_jet_bound_at L $ hF.contDiffAt_open slowPositiveTime_isOpen hLp) (by positivity)
    _ ≤ q ^ b * (K * (q⁻¹) ^ n) := by
      gcongr
      have hqL : qCoord a (L p) = 1 := by
        have h := congrArg Prod.fst (hid q0 hp)
        change qCoord a (L p) = q⁻¹ * q at h
        exact h.trans (inv_mul_cancel₀ hq.ne')
      exact hbound (L p) hLp (by simp [hqL])
        (by simpa [L, q, xCoord, div_eq_inv_mul] using hx) n le_rfl
    _ = K * q ^ (b - n) := by rw [rpow_sub hq, rpow_natCast, inv_pow]; ring
def powerLift (b : ℝ) (y : SlowPoint) := y.1 ^ b
section
variable (y : SlowPoint)
def etaLift := y.2.2 / y.1 ^ D a
def xLift := y.2.1 / y.1
end
theorem powerLift_contDiffOn b : SmOn (powerLift b) positiveTime := fun y hy ↦
  (contDiffAt_fst.rpow_const_of_ne $ ne_of_gt hy).contDiffWithinAt
theorem etaLift_contDiffOn : SmOn (etaLift a) positiveTime := fun y hy ↦
  (contDiffAt_snd.snd.div (contDiffAt_fst.rpow_const_of_ne $ ne_of_gt hy)
    $ ne_of_gt $ rpow_pos_of_pos hy _).contDiffWithinAt
theorem xLift_contDiffOn : SmOn xLift positiveTime := fun y hy ↦
  (contDiffAt_snd.fst.div contDiffAt_fst $ ne_of_gt hy).contDiffWithinAt
theorem powerLift_homogeneous b (hr : 0 < r) (hy : y ∈ positiveTime) :
    powerLift b (dilation a r y) = r ^ b * powerLift b y :=
  mul_rpow hr.le $ le_of_lt hy
variable {y : SlowPoint}
section
variable (a : ℝ) (hr : 0 < r)
include hr
theorem etaLift_homogeneous (hy : y ∈ positiveTime) :
    etaLift a (dilation a r y) = r ^ (0 : ℝ) * etaLift a y := by
  simp [etaLift, mul_rpow hr.le $ le_of_lt hy]
  field_simp
theorem xLift_homogeneous :
    xLift (dilation a r y) = r ^ (0 : ℝ) * xLift y := by
  simp [xLift, mul_div_mul_left _ _ hr.ne']
end
-- Cartesian input carries time first; similarity input carries radius first.
def timeShift (p : SlowPoint) : SlowPoint := (p.2.1, (1 - p.1, p.2.2))
def physicalQ := qCoord a ∘ timeShift
def physicalEta := etaCoord a ∘ timeShift
def physicalX := xCoord a ∘ timeShift
variable {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
include ha ha1
theorem physicalEta_abs_lt_one (hp : p.1 < 1) : |physicalEta a p| < 1 :=
  coordinateEta_abs_lt_one ha ha1 $ sub_pos.mpr hp
variable (lo hi : ℝ) (n : ℕ)
open Prod in
theorem physical_homogeneous_derivative_bound {b : ℝ} (hg : SmOn g positiveTime)
    (hhom : ∀ r > 0, ∀ y ∈ positiveTime, g (dilation a r y) = r ^ b • g y) :
    ∃ C, 0 < C ∧ ∀ p : SlowPoint, p.1 < 1 →
      physicalQ a p ≤ 1 → physicalX a p ∈ Icc lo hi →
      ‖jDeriv n ((g ∘ inverseCoordinates a) ∘ timeShift) p‖ ≤ C * physicalQ a p ^ (b - n) := by
  let ⟨C, hC, H⟩ := homogeneous_derivative_bound ha ha1 hg hhom lo hi n
  refine ⟨C, hC, fun p hp hq hx ↦ le_of_eq_of_le ?_ (H (timeShift p) (sub_pos.mpr hp) hq hx)⟩
  let T : IsoR SlowPoint SlowPoint :=
    { toFun y := (y.2.1, (-y.1, y.2.2))
      invFun y := (-y.2.1, (y.1, y.2.2))
      left_inv y := by simp
      right_inv y := by simp
      map_add' x y := by simp [add_def, add_comm]
      map_smul' c y := by simp [smul_def]
      norm_map' y := by simp [norm_def, max_left_comm] }
  have e y : timeShift y = (0, (1, 0)) + T y := by
    change (y.2.1, (1 - y.1, y.2.2)) = (0 + y.2.1, (1 + -y.1, 0 + y.2.2))
    simp [sub_eq_add_neg]
  rw [show (g ∘ inverseCoordinates a) ∘ timeShift = ((g ∘ inverseCoordinates a) $ (0, (1, 0)) + ·) ∘ T from
    funext fun y ↦ congrArg _ $ e y, T.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_left, ← e]

end PhysicalCoordinateBounds
-- === NavierStokes.RadialFluxResidual ===
namespace RadialFluxResidual
def radialB (V : Profile) :=
  fun p ↦ -V p / (2 * p.2.1)
variable {V : Profile} (hV : DfAt V p) (hs : p.2.1 ≠ 0)
include hV hs
theorem fderiv_radialB_apply :
    fderiv ℝ (radialB V) p v = radialB (fderiv ℝ V · v) p + 2 * v.2.1 * radialB (radialB V) p := by
  rw [(show HasFDerivAt (radialB V) _ p from hV.hasFDerivAt.neg.mul $ (hasDerivAt_inv $ by positivity).comp_hasFDerivAt p $ hasFDerivAt_snd.fst.const_mul 2).fderiv]
  unfold radialB
  simp
  ring
theorem differentiableAt_radialB :
    DfAt (radialB V) p := by
  unfold radialB DfAt Profile at *
  fun_prop (disch := positivity)
end RadialFluxResidual
-- === NavierStokes.SlowExpansionResidual ===
namespace SlowExpansionResidual
open RadialFluxResidual AxisymmetricResidual CoordinateAlgebra Finset Real
open SimilarityProfile hiding D partialS partialT partialZ
variable {p : ProfilePoint} {ι : Type*}
def slowOrder h (n : ℕ) := 2 * (n : ℝ) * h
section
variable (N : ℕ)
def finiteSeries (q h b : ℝ) (a : Nseq) :=
  ∑ n ∈ range (N + 1), q ^ (b + slowOrder h n) * a n
def pairs :=
  range (N + 1) ×ˢ range (N + 1)
variable (w : Nseq) (K : ℕ → Nseq)
def convolution n :=
  ∑ ij ∈ antidiagonal n, K ij.1 ij.2
def pairTail :=
  ∑ ij ∈ pairs N with N < ij.1 + ij.2, w (ij.1 + ij.2) * K ij.1 ij.2
end
theorem finiteSeries_mul (hq : 0 < r) :
    finiteSeries N r h b x * finiteSeries N r h c y =
      ∑ ij ∈ pairs N, r ^ (b + c + slowOrder h (ij.1 + ij.2)) * (x ij.1 * y ij.2) := by
  unfold finiteSeries pairs slowOrder
  simp [sum_mul_sum, sum_product, mul_add, add_mul, rpow_add hq]
  grind
theorem pair_sum_split :
    (∑ n ∈ range (N + 1), w n * convolution K n) = (∑ ij ∈ pairs N, w (ij.1 + ij.2) * K ij.1 ij.2) - pairTail N w K := by
  rw [eq_sub_iff_add_eq, ← sum_filter_add_sum_filter_not (pairs N) fun ij ↦ ij.1 + ij.2 ∈ range (N + 1), ← sum_fiberwise_eq_sum_filter, pairTail]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [convolution, mul_sum]
  refine sum_congr ?_ fun ij hij ↦ by simp_all
  ext
  simp [pairs] at *
  omega
  simp_all
theorem shifted_sum {w a : Nseq} :
    (∑ n ∈ range (N + 1), w n * previous a n) = (∑ n ∈ range (N + 1), w (n + 1) * a n) - w (N + 1) * a N := by
  rw [sum_range_succ', sum_range_succ]
  simp
def recurrence (L : Nseq) K A n :=
  L n + convolution K n - previous A n
def transportLinear X m (gt gx gxx source : Nseq) n :=
  gt n - 2 * (X * gxx n + m * gx n) + source n
def transportPair X α (v u g gx gz : Nseq) i j :=
  v i * (gx j + α * g j / X) + u i * gz j
theorem derivativeAlong_sum {s} {f : ι → Profile} v {p} (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    fderiv ℝ (fun y ↦ ∑ i ∈ s, f i y) p v =
      ∑ i ∈ s, fderiv ℝ (f i) p v := by
  simp [fderiv_fun_sum hf]
def finiteProfile N h b (f : ℕ → InnerProfile) :=
  fun p ↦ ∑ n ∈ range (N + 1), pullback h (b + slowOrder h n) (f n) p
section
variable {h b} (hh : 0 < h) (hh1 : h < 1 / 2) (N) (f : ℕ → InnerProfile) (hp : p.1 < 1) (hf : ∀ n ≤ N, DfAt (f n) $ inner h p)
include hh hh1 hp hf
theorem partialS_finiteProfile :
    partialS (finiteProfile N h b f) p =
      finiteProfile N h (b - 1) (partialX $ f ·) p :=
  (derivativeAlong_sum _ fun n hn ↦ pullback_differentiableAt hh hh1 hp $ hf n $ by simp_all).trans $ sum_congr rfl fun n hn ↦ (partialS_pullback hh hh1 hp $ hf n $ by simp_all).trans $ by grind
theorem partialZ_finiteProfile :
    partialZ (finiteProfile N h b f) p =
      finiteProfile N h (b - D h)
        (fun n ↦ Z h (b + slowOrder h n) $ f n) p :=
  (derivativeAlong_sum _ fun n hn ↦ pullback_differentiableAt hh hh1 hp $ hf n $ by simp_all).trans $ sum_congr rfl fun n hn ↦ (partialZ_pullback hh hh1 hp $ hf n $ by simp_all).trans $ by grind
end
def Z2 h b f :=
  Z h (b - D h) $ Z h b f
def transportResidual α m (V U G source : Profile) p :=
  partialT G p + V p * (partialS G p + α * (G p / p.2.1)) +
    U p * partialZ G p -
    (2 * p.2.1 * partialS (partialS G) p + 2 * m * partialS G p + partialZ (partialZ G) p) +
    source p
def transportCoefficient h e α m (v u f source : ℕ → InnerProfile)
    n w :=
  recurrence
    (transportLinear w.1 m (fun j ↦ T h (e + slowOrder h j) (f j) w)
      (fun j ↦ partialX (f j) w) (fun j ↦ partialX (partialX $ f j) w) (source · w))
    (transportPair w.1 α (v · w) (u · w) (f · w)
      (fun j ↦ partialX (f j) w) fun j ↦ Z h (e + slowOrder h j) (f j) w)
    (fun j ↦ Z2 h (e + slowOrder h j) (f j) w) n
def transportTail N (q h e α : ℝ) (v u f : ℕ → InnerProfile) w :=
  pairTail N (fun n ↦ q ^ (e - 1 + slowOrder h n))
    (transportPair w.1 α (v · w) (u · w) (f · w)
      (fun j ↦ partialX (f j) w) fun j ↦ Z h (e + slowOrder h j) (f j) w) -
    q ^ (e - 1 + slowOrder h (N + 1)) * Z2 h (e + slowOrder h N) (f N) w
attribute [local simp] finiteSeries mul_sum sub_add_eq_add_sub
section
variable {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hp : p.1 < 1)
include hh hh1 hp
theorem q_mul_X :
    q h p * (inner h p).1 = p.2.1 :=
  mul_div_cancel₀ _ $ ne_of_gt $ q_pos hh hh1 hp
theorem transport_finiteProfile (hf : ∀ n ≤ N, ContDiffAt ℝ 2 (f n) $ inner h p) :
    transportResidual α m (finiteProfile N h 0 v)
      (finiteProfile N h (-A h) u) (finiteProfile N h e f)
      (finiteProfile N h (e - 1) source) p =
    finiteSeries N (q h p) h (e - 1)
      (transportCoefficient h e α m v u f source · $ inner h p) +
    transportTail N (q h p) h e α v u f (inner h p) := by
  have hq := q_pos hh hh1 hp
  have hev := (continuousAt_fst.eventually $ Iio_mem_nhds hp).and $ (finite_le_nat N).eventually_all.2 ((inner_smoothAt hh hh1 hp).continuousAt.eventually $ ev2 $ hf · ·)
  have hd := hev.self_of_nhds.2
  unfold transportResidual
  rw [show partialT (finiteProfile N h e f) p = _ from
      (derivativeAlong_sum _ fun n hn ↦ pullback_differentiableAt hh hh1 hp $ hd n $ by simp_all).trans $ sum_congr rfl fun n hn ↦ partialT_pullback hh hh1 hp $ hd n $ by simp_all,
    partialS_finiteProfile hh hh1 N f hp hd, partialZ_finiteProfile hh hh1 N f hp hd,
    show partialS _ p = _ from (DFunLike.congr_fun (EventuallyEq.fderiv_eq $ hev.mono fun y ↦ And.elim $ partialS_finiteProfile hh hh1 N f) _).trans $ partialS_finiteProfile hh hh1 N _ hp fun n hn ↦ dd (hf n hn) _,
    show partialZ _ p = _ from (DFunLike.congr_fun (EventuallyEq.fderiv_eq $ hev.mono fun y ↦ And.elim $ partialZ_finiteProfile hh hh1 N f) _).trans $ partialZ_finiteProfile hh hh1 N _ hp fun n hn ↦ (Z_smoothAt (hf n hn) $ ne_of_gt $ L_pos hh hh1 hp).differentiableAt_one]
  unfold finiteProfile pullback
  simp only [← finiteSeries.eq_1, ← q_mul_X hh hh1 hp]
  set S := finiteSeries N (q h p) h
  rw [show ∀ a b, S _ a + α * (S e b / _) = S (e - 1) (fun n ↦ a n + α * b n / (inner h p).1) by
      simp [S, sum_div, ← sum_add_distrib, rpow_sub_one hq.ne']
      grind, finiteSeries_mul hq, finiteSeries_mul hq, show -A h + _ = e - 1 by
        unfold A D
        ring, show ∀ a b, 2 * _ * S _ a + 2 * m * S _ b = S (e - 1) (fun n ↦ 2 * _) by
      intro a b
      simp [S, ← sum_add_distrib, rpow_sub_one hq.ne']
      field_simp]
  unfold transportCoefficient transportTail recurrence transportLinear transportPair Z2 S
  simp [mul_add, mul_sub, sum_add_distrib, pair_sum_split, shifted_sum, show ∀ n : ℕ, e - D h - D h + slowOrder h n = e - 1 + slowOrder h (n + 1) by
    unfold slowOrder D
    grind]
  ring
end
structure SlowProfiles where
  (phi axial flux pressure : ℕ → InnerProfile)
variable (h) (f : SlowProfiles) (n : ℕ)
def angularExponent := -A h - 1 / 2
def axialExponent := -A h
def pressureExponent := -2 * A h
section
variable (N) (h : ℝ)
def slowSwirl C (f : SlowProfiles) :=
  fun p ↦ C⁻¹ * finiteProfile N h (angularExponent h) f.phi p
variable (f : SlowProfiles)
def slowFlux := finiteProfile N h 0 f.flux
def slowAxial :=
  finiteProfile N h (axialExponent h) f.axial
def slowPressure :=
  finiteProfile N h (pressureExponent h) f.pressure
end
def axialPressureSource :=
  Z h (pressureExponent h + slowOrder h n) $ f.pressure n
def angularCoefficient :=
  transportCoefficient h (angularExponent h) 1 2 f.flux f.axial f.phi (fun _ _ ↦ 0) n
def axialCoefficient :=
  transportCoefficient h (axialExponent h) 0 1 f.flux f.axial f.axial (axialPressureSource h f) n
def omegaCoefficient :=
  transportCoefficient h 0 (-(1 / 2)) 0 f.flux f.axial f.flux (fun _ _ ↦ 0) n
def pressureCoefficient h C f n w :=
  partialX (f.pressure n) w - C⁻¹ ^ 2 * convolution (fun i j ↦ f.phi i w * f.phi j w) n +
    previous (omegaCoefficient h f · w) n / (2 * w.1)
@[simp] theorem finiteProfile_zero N h b :
    finiteProfile N h b (fun _ _ ↦ 0) = fun _ ↦ 0 := by
  ext
  unfold finiteProfile pullback
  simp
theorem pressure_series_identity (hq : 0 < r) (hX : 0 < Y) :
    let S := finiteSeries N r h
    let E := pressureExponent h
    let K := (phi · * phi ·)
    let W n := r ^ (E + slowOrder h n)
    let T := 2 * Y
    let G n := px n - C⁻¹ ^ 2 * convolution K n + previous omega n / T
    S (-1) omega + tail +
      2 * (r * Y) * (S (E - 1) px -
        (C⁻¹ * S (angularExponent h) phi) ^ 2) =
    T * S E G +
      (tail + W (N + 1) * omega N -
        T * C⁻¹ ^ 2 * pairTail N W K) := by
  intro S E K W T G
  have hsq : r * S (angularExponent h) phi ^ 2 = S E (convolution K) + pairTail N W K := by
    unfold S E K W
    rw [pow_two, finiteSeries_mul hq, mul_sum, finiteSeries, pair_sum_split, sub_add_cancel]
    congr! 1
    rw [← mul_assoc, mul_comm r, ← rpow_add_one hq.ne']
    unfold angularExponent pressureExponent
    ring_nf
  have hshift : S E (previous omega) = S (-1) omega - _ :=
    shifted_sum.trans $ congrArg (· - _) $ sum_congr rfl fun n _ ↦ by
      grind [slowOrder, pressureExponent, A]
  have hlin : T * S E G = 2 * (r * Y) * S (E - 1) px - T * C⁻¹ ^ 2 * S E (convolution K) + S E (previous omega) := by
    unfold S G E T
    simp [← sum_sub_distrib, ← sum_add_distrib, rpow_sub_one hq.ne']
    field_simp
  grind
def pressureTail N q h C f w :=
  transportTail N q h 0 (-(1 / 2)) f.flux f.axial f.flux w +
    q ^ (pressureExponent h + slowOrder h (N + 1)) * omegaCoefficient h f N w -
    2 * w.1 * C⁻¹ ^ 2 * pairTail N (fun n ↦ q ^ (pressureExponent h + slowOrder h n))
      (fun i j ↦ f.phi i w * f.phi j w)
attribute [local simp] radialB slowFlux profilePoint
theorem residualRadial_radialB (hs : p.2.1 ≠ 0) (hV : ContDiffAt ℝ 2 V p) :
    let s := 2 * p.2.1
    residualRadial (radialB V) F U P p * s = transportResidual (-(1 / 2)) 0 V U V (fun _ ↦ 0) p + s * (partialS P p - F p ^ 2) := by
  have hd := hV.differentiableAt two_ne_zero
  have hdb := differentiableAt_radialB hd hs
  have h2 := differentiableAt_radialB hdb hs
  unfold residualRadial advectionRadial laplaceWeighted transportResidual partialS partialZ partialT
  simp only [fun v ↦ EventuallyEq.fderiv_eq (𝕜 := ℝ) $ ((ev2 hV).and $ continuousAt_snd.fst.eventually_ne hs).mono fun _ ↦ And.elim $ fderiv_radialB_apply (v := v), fderiv_fun_add (differentiableAt_radialB (dd hV _) hs) (h2.const_mul _), fderiv_const_mul h2]
  simp [fderiv_radialB_apply, *, dd hV]
  grind
variable (N)
def slowVelocity h C f :=
  AxisymmetricResidual.velocity (radialB $ slowFlux N h f)
    (slowSwirl N h C f) $ slowAxial N h f
def slowPressureField h f := pressure $ slowPressure N h f
theorem slowVelocity_components h C f
    t x :
    slowVelocity N h C f (t, x) =
      pack
        (x 0 * (slowFlux N h f (profilePoint t x) / (2 * radialEnergy x)) -
          x 1 * slowSwirl N h C f (profilePoint t x))
        (x 1 * (slowFlux N h f (profilePoint t x) / (2 * radialEnergy x)) +
          x 0 * slowSwirl N h C f (profilePoint t x))
        (slowAxial N h f $ profilePoint t x) := by
  unfold slowVelocity AxisymmetricResidual.velocity componentX componentY lift
  simp
  ring_nf
def angularExpansion q h C f
    w :=
  C⁻¹ * (finiteSeries N q h (angularExponent h - 1) (angularCoefficient h f · w) +
    transportTail N q h (angularExponent h) 1 f.flux f.axial f.phi w)
def axialExpansion q h f
    w :=
  finiteSeries N q h (axialExponent h - 1) (axialCoefficient h f · w) +
    transportTail N q h (axialExponent h) 0 f.flux f.axial f.axial w
def radialFluxExpansion q h C f
    w :=
  2 * w.1 * finiteSeries N q h (pressureExponent h) (pressureCoefficient h C f · w) +
    pressureTail N q h C f w
theorem navierStokesResidual_slowVelocity {h} (hh : 0 < h) (hh1 : h < 1 / 2)
    N C f {t x}
    (ht : t < 1) (hs : 0 < radialEnergy x)
    (hv : ∀ n ≤ N, ContDiffAt ℝ 2 (f.flux n)
      $ inner h $ profilePoint t x)
    (hf : ∀ n ≤ N, ContDiffAt ℝ 2 (f.phi n)
      $ inner h $ profilePoint t x)
    (hu : ∀ n ≤ N, ContDiffAt ℝ 2 (f.axial n)
      $ inner h $ profilePoint t x)
    (hpi : ∀ n ≤ N, DfAt (f.pressure n)
      $ inner h $ profilePoint t x) :
    navierStokesResidual (slowVelocity N h C f) (slowPressureField N h f) t x =
      let q := q h $ profilePoint t x
      let w := inner h $ profilePoint t x
      pack
        (x 0 * (radialFluxExpansion N q h C f w / (2 * radialEnergy x)) -
          x 1 * angularExpansion N q h C f w)
        (x 1 * (radialFluxExpansion N q h C f w / (2 * radialEnergy x)) +
          x 0 * angularExpansion N q h C f w)
        (axialExpansion N q h f w) := by
  let P := profilePoint t x
  have hV : ContDiffAt ℝ 2 (slowFlux N h f) P :=
    .sum (pullback_smoothAt hh hh1 ht $ hv · $ mem_range_succ_iff.1 ·)
  refine Eq.trans (LocalAxisymmetricResidual.navierStokesResidual_velocity (hV.neg.div (contDiffAt_const.mul contDiffAt_snd.fst)
    $ mul_ne_zero two_ne_zero $ ne_of_gt hs) (contDiffAt_const.mul $ .sum (pullback_smoothAt hh hh1 ht $ hf · $ mem_range_succ_iff.1 ·)) (.sum (pullback_smoothAt hh hh1 ht $ hu · $ mem_range_succ_iff.1 ·)) $ .fun_sum (pullback_differentiableAt hh hh1 ht $ hpi · $ mem_range_succ_iff.1 ·)) ?_
  rw [show residualRadial _ _ _ _ P = radialFluxExpansion N _ h C f _ / (2 * radialEnergy x) by
      rw [eq_div_iff $ by positivity]
      apply (residualRadial_radialB hs.ne' hV).trans
      unfold slowFlux slowAxial axialExponent slowPressure
      rw [← finiteProfile_zero N h $ 0 - 1, transport_finiteProfile hh hh1 ht hv, zero_sub, partialS_finiteProfile hh hh1 _ _ ht hpi, ← q_mul_X hh hh1 ht]
      exact pressure_series_identity _ (q_pos hh hh1 ht) $ div_pos hs $ q_pos hh hh1 ht, show residualAngular _ _ _ P = -angularExpansion N _ h C f _ by
            apply Eq.trans _ $ congrArg (-(C⁻¹ * ·)) $ transport_finiteProfile hh hh1 ht hf
            have hc (G : Profile) : rDeriv (C⁻¹ * G ·) = _ := fderiv_const_smul_field C⁻¹
            unfold residualAngular advectionAngular laplaceWeighted transportResidual slowSwirl slowAxial axialExponent partialT partialS partialZ
            simp +zetaDelta [hc]
            grind]
  congr 1
  ring
  ring
  apply Eq.trans _ $ transport_finiteProfile hh hh1 ht hu
  unfold residualAxial advectionAxial laplaceScalar transportResidual slowAxial axialExponent axialPressureSource slowPressure
  rw [partialZ_finiteProfile hh hh1 _ _ ht hpi]
  unfold pressureExponent A D
  simp
  grind
end SlowExpansionResidual
-- === NavierStokes.SlowBorelBase ===
namespace SlowBorelBase
open CoordinateAlgebra DiagonalJetBounds DiagonalScale PhysicalCoordinateBounds ProfileHistories Real SlowExpansionResidual SolenoidalDiagonal ContinuousMultilinearMap SpatialCurl JetBounds SmoothParameterIntegral
open Finset hiding Icc Iio
open SimilarityProfile hiding D partialS partialT partialZ
open Prod (fst)
variable {t : ℝ} {j} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
abbrev Inner := ℝ × ℝ
abbrev Chart := ℝ × Inner
def scaleMap (q : ℝ) : LinR Chart Chart :=
  SpatialBorelExtension.timeScale q
@[simp] theorem scaleMap_apply q y : scaleMap q y = (q * y.1, y.2) := rfl
section
variable (c b : ℝ) (f : Inner → V) (y : Chart)
def powerCoefficient := y.1 ^ b • f y.2
def powerStage :=
  scaledCutoff c y.1 • powerCoefficient b f y
end
def blownJet m (F : Chart → V) (y : Chart) :=
  iteratedFDeriv ℝ m (F ∘ scaleMap y.1) (1, y.2)
theorem exists_template_jet_bound {f : Inner → V} (hf : Sm f) b (hK : IsCompact K) m :
    ∃ C, 0 < C ∧ ∀ c : ℕ, ∀ q > 0, ∀ w ∈ K,
      ‖blownJet m (powerStage c b f) (q, w)‖ ≤ if c * q ≤ 1 then C * q ^ b else 0 := by
  let T c (y : Chart) := cutoff (c * y.1) • y.1 ^ b • f y.2
  have : ContDiff ℝ ∞ (cutoff ·) := cutoff_contDiff
  have hT z (hz : z.2.1 = 1) : ContDiffAt ℝ ∞ (uncurry T) z := by
    fun_prop (disch := grind)
  choose D hD using ((isCompact_Icc : IsCompact unitInterval).prod $ isCompact_singleton.prod hK).exists_bound_of_continuousOn fun z hz ↦ (contDiffAt_partial_iteratedFDeriv T m _ _ $ hT z hz.2.1).continuousAt.continuousWithinAt
  use max D 1, by positivity
  intro c q hq w hw
  unfold blownJet
  rw [((show powerStage c b f ∘ scaleMap q =ᶠ[𝓝 _] (q ^ b • T (c * q) ·) by
    filter_upwards [continuousAt_fst $ Ioi_mem_nhds one_pos] with y hy
    unfold powerStage powerCoefficient scaledCutoff T
    simp [mul_rpow hq.le hy.le, smul_smul]
    field_simp).iteratedFDeriv ℝ m).self_of_nhds, norm_const_smul_jet
      (g := T (c * q)) (by
        unfold SmAt
        fun_prop (disch := simp)),
    norm_of_nonneg $ rpow_nonneg hq.le b, mul_comm]
  split_ifs with hcq
  gcongr
  grind [hD (c * q, 1, w) ⟨⟨by positivity, hcq⟩, rfl, hw⟩]
  simp [(iteratedFDeriv_eventuallyEq (show T (c * q) =ᶠ[𝓝 (1, w)] 0 by
      filter_upwards [(scaledCutoff_eventually_zero (a := c * q) $ by simpa [abs_of_pos hq] using hcq).comp_tendsto continuousAt_fst] with y hy
      simp_all [T, scaledCutoff]) m).self_of_nhds]
section
variable (a : ℕ → ℕ) (h : ℝ) (f : ℕ → Inner → V)
def positiveCoefficient (j : ℕ) :=
  if j = 0 then 0 else powerCoefficient (2 * h * j) $ f j
def slowStage :=
  cutStage (fun j ↦ a j) fst $ positiveCoefficient h f
def positiveSum :=
  potentialSum (fun j ↦ a j) fst $ positiveCoefficient h f
def slowSum (y : Chart) :=
  f 0 y.2 + positiveSum a h f y
@[simp] theorem slowStage_zero :
    slowStage a h f 0 = 0 :=
  funext fun _ ↦ smul_zero _
def uncutPrefix J y :=
  f 0 y.2 + ∑ j ∈ range (J + 1), positiveCoefficient h f j y
theorem uncutPrefix_eq_sum J y :
    uncutPrefix h f J y =
      ∑ j ∈ range (J + 1), powerCoefficient (2 * h * j) (f j) y := by
  unfold uncutPrefix positiveCoefficient powerCoefficient
  simp [sum_range_succ', add_comm]
end
theorem slowStage_eq (hj : j ≠ 0) a h (f : ℕ → Inner → V) : slowStage a h f j = powerStage (a j) (2 * h * j) (f j) :=
  funext fun _ ↦ congrArg _ $ congrFun (if_neg hj) _
structure AdmissibleScales (h : ℝ) (f : ℕ → Inner → V) (K : Set Inner)
    (a : ℕ → ℕ) : Prop where
  positive : ∀ j, 0 < a j
  strictMono : StrictMono a
  ordinary : ∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q, 0 < q → q ≤ 1 →
    ∀ w ∈ K, ‖jDeriv m (slowStage a h f j) (q, w)‖ ≤
      (1 / 2) ^ j * q ^ (h * j - m)
  blown : ∀ j, 1 ≤ j → ∀ m, m ≤ j + 2 → ∀ q, 0 < q → q ≤ 1 →
    ∀ w ∈ K, ‖blownJet m (slowStage a h f j) (q, w)‖ ≤
      (1 / 2) ^ j * q ^ (h * j)
variable {K : Set Inner}
section
variable {f : ℕ → Inner → V} (hf : ∀ j, Sm $ f j)
include hf
theorem positiveCoefficient_smoothAt (hy : 0 < y.1) :
    SmAt (positiveCoefficient h f j) y := by
  unfold SmAt positiveCoefficient powerCoefficient
  split_ifs
  exact contDiffAt_const
  fun_prop (disch := grind)
theorem slowStage_smoothAt (hy : 0 < y.1) : SmAt (slowStage a h f j) y :=
  ((scaledCutoff_contDiff _).comp_contDiffAt y contDiffAt_fst
    ).smul
    $ positiveCoefficient_smoothAt hf hy
theorem exists_admissibleScales {h} (hh : 0 < h)
    {K} (hK : IsCompact K) B :
    ∃ a, B ≤ a 0 ∧ AdmissibleScales h f K a := by
  choose C hCpos hC using fun j ↦ exists_template_jet_bound (hf j) (2 * h * j) hK
  choose a haB hapos _ hamono hasmall using exists_diagonal_scales C (2 * h * ·) (by aesop) B
  refine (fun hb ↦ ⟨a, haB, hapos, hamono, ?_, hb⟩) ?_
  all_goals intro j hj m hm q hq hq1 w hw
  grw [slowStage_eq $ by omega, hC j m _ q hq w hw]
  split_ifs
  rw [mul_assoc 2, two_mul, rpow_add hq, ← mul_assoc]
  gcongr
  simpa [mul_assoc] using le_trans (le_abs_self _) $ hasmall j hj m hm q hq $ (le_div_iff₀ $ by simp_all).2 $ by nlinarith
  positivity
  rw [show slowStage a h f j = (slowStage a h f j ∘ scaleMap q) ∘ scaleMap q⁻¹ by
    ext
    simp [ne_of_gt hq]]
  apply le_trans (linear_jet_bound_at _ $ .comp _ (by simpa [ne_of_gt hq] using slowStage_smoothAt hf hq) $ by fun_prop)
  rw [rpow_sub hq, rpow_natCast, div_eq_mul_inv _ (q ^ m), ← inv_pow, ← mul_assoc]
  gcongr
  simpa [blownJet, ne_of_gt hq] using hb j hj m hm q hq hq1 w hw
  exact SpatialBorelExtension.norm_timeScale_le $ (one_le_inv₀ hq).2 hq1
theorem exists_stage_blown_power_bound (hK : IsCompact K)
    a h j m :
    ∃ C, 0 < C ∧ ∀ q, 0 < q → ∀ w ∈ K,
      ‖blownJet m (slowStage a h f j) (q, w)‖ ≤ C * q ^ (2 * h * j) := by
  choose C hC hb using exists_template_jet_bound (hf j) (2 * h * j) hK m
  use C, hC
  intro q hq w hw
  cases j
  unfold blownJet
  simp
  positivity
  grw [slowStage_eq $ by simp, hb _ q hq w hw]
  split_ifs
  rfl
  positivity
end
variable {y : Chart}
section
variable {a : ℕ → ℕ} (ha : StrictMono a) {f : ℕ → Inner → V} (hf : ∀ j, Sm $ f j) (h : ℝ) (hy : 0 < y.1)
include ha hf hy
theorem positiveSum_smoothAt : SmAt (positiveSum a h f) y :=
  (tsum_jet_identity (eventually_zero_tail (realScales_tendsto ha) continuousAt_fst hy _) fun j ↦ slowStage_smoothAt hf hy).1
theorem slowSum_smoothAt : SmAt (slowSum a h f) y :=
  ((hf 0).comp contDiff_snd).contDiffAt.add $ positiveSum_smoothAt ha hf h hy
end
attribute [local simp] positiveSum potentialSum
theorem normalized_correction_bound {a h} (hh : 0 < h)
    {f : ℕ → Inner → V} (hf : ∀ j, Sm $ f j)
 (hK : IsCompact K) (ha : AdmissibleScales h f K a) m :
    ∃ C, 0 < C ∧ ∀ q, 0 < q → q ≤ 1 → ∀ w ∈ K,
      ‖blownJet m (fun y ↦ slowSum a h f y - f 0 y.2) (q, w)‖ ≤ C * q ^ (2 * h) := by
  let J := m + 1
  choose C hC hCb using (exists_stage_blown_power_bound hf hK a h · m)
  use (1 / 2) ^ J + ∑ j ∈ range (J + 1), |C j|, by positivity
  intro q hq hq1 w hw
  have hc {H : Chart → V} (hH : SmAt H (q, w)) : ContDiffAt ℝ m (H ∘ scaleMap q) (1, w) :=
    contDiffAt_infty.1 (.comp _ (by simp_all) $ by fun_prop) m
  unfold slowSum blownJet
  simp only [add_sub_cancel_left]
  grw [norm_le_norm_sub_add, ← iteratedFDeriv_sub_apply (hc $ positiveSum_smoothAt ha.strictMono hf h hq) $ .sum fun j _ ↦ hc $ slowStage_smoothAt hf hq, iteratedFDeriv_fun_sum_apply fun j _ ↦ hc $ slowStage_smoothAt hf hq, add_mul, norm_sum_le, sum_mul]
  gcongr with (_ | j)
  grw [← rpow_le_rpow_of_exponent_ge hq hq1 ?_]
  simpa [slowStage, Pi.sub_def] using norm_tsum_sub_prefix_jet_le ((eventually_zero_tail (realScales_tendsto ha.strictMono) continuousAt_fst hq _).imp fun N ↦ ((scaleMap q).continuous.tendsto' _ (q, w) $ by simp).eventually) (fun j ↦ .comp _ (by simpa [slowStage] using slowStage_smoothAt hf hq) $ by fun_prop) _ (Nat.mono_cast.const_mul hh.le) 0 q hq hq1 J m fun j hj ↦ by simpa [blownJet, slowStage, comp_def] using ha.blown j (by omega) m (by omega) q hq hq1 w hw
  unfold J
  simp
  nlinarith
  simp
  positivity
  exact le_trans (hCb _ q hq w hw) $ by bound
variable {p : Chart} {a : ℕ → ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : LinR V W)
def innerBox (lo hi : ℝ) : Set Inner := Icc lo hi ×ˢ uIcc1
theorem innerBox_isCompact lo hi : IsCompact $ innerBox lo hi :=
  isCompact_Icc.prod isCompact_Icc
def physicalChart (h : ℝ) (p : Chart) : Chart :=
  (physicalQ (2 * h) p, physicalX (2 * h) p, physicalEta (2 * h) p)
section
variable {h lo hi : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hp : p.1 < 1)
include hh hh1 hp
theorem physicalChart_positive : 0 < (physicalChart h p).1 :=
  q_pos hh hh1 hp
theorem physicalChart_smoothAt : SmAt (physicalChart h) p :=
  (q_smoothAt hh hh1 hp).prodMk $ inner_smoothAt hh hh1 hp
theorem physicalChart_inner_mem (hX : physicalX (2 * h) p ∈ Icc lo hi) :
    (physicalChart h p).2 ∈ innerBox lo hi :=
  ⟨hX, abs_le.mp $ le_of_lt $ physicalEta_abs_lt_one (by positivity) (by linarith) hp⟩
end
@[simp] theorem physicalChart_eq h p :
    physicalChart h p = (q h p, inner h p) := rfl
section
variable (a) (h b : ℝ) (f : ℕ → Inner → V)
def physicalProfile p := (physicalChart h p).1 ^ b • slowSum a h f (physicalChart h p)
def physicalUncutPrefix J p := (physicalChart h p).1 ^ b • uncutPrefix h f J (physicalChart h p)
def cartesianProfile
    (z : SpaceTime) :=
  physicalProfile a h b f $ profilePoint z.1 z.2
def cartesianUncutPrefix J
    (z : SpaceTime) :=
  physicalUncutPrefix h b f J $ profilePoint z.1 z.2
end
section
variable (ha : StrictMono a) {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {f : ℕ → Inner → V} (hf : ∀ j, Sm $ f j) (b : ℝ)
include ha hh hh1 hf
theorem physicalProfile_smoothAt (hp : p.1 < 1) :
    SmAt (physicalProfile a h b f) p :=
  have hc := physicalChart_smoothAt hh hh1 hp
  have h0 := physicalChart_positive hh hh1 hp
  (hc.fst.rpow_const_of_ne $ ne_of_gt h0).smul
    $ (slowSum_smoothAt ha hf h h0).comp p hc
theorem physicalProfile_smoothOn :
    SmOn (physicalProfile a h b f) $ Iio 1 ×ˢ univ :=
  fun _ hp ↦ (physicalProfile_smoothAt ha hh hh1 hf b hp.1).contDiffWithinAt
end
theorem slowStage_map :
    slowStage a h (L $ f · ·) j = L ∘ slowStage a h f j := by
  ext
  unfold slowStage cutStage positiveCoefficient powerCoefficient
  simp [ite_apply, apply_ite L]
theorem slowSum_map {a} (ha : StrictMono a) h f (hy : 0 < y.1) :
    slowSum a h (fun n w ↦ L $ f n w) y = L (slowSum a h f y) := by
  simp [slowSum, ← slowStage.eq_1, slowStage_map]
  exact (L.map_tsum $ summable_cutStage (realScales_tendsto ha) continuousAt_fst hy _).symm
attribute [local simp] cutStage positiveCoefficient powerCoefficient
theorem AdmissibleScales.map {a h f K}
    (ha : AdmissibleScales h f K a) (hf : ∀ j, Sm $ f j)
    (L : LinR V W) (hL : norm L ≤ 1) :
    AdmissibleScales h (fun j w ↦ L $ f j w) K a := by
  refine { ha with ordinary := ?_, blown := ?_ }
  all_goals
    intro j hj m hm q hq hq1 w hw
    simp only [slowStage_map, blownJet, comp_assoc]
    grw [L.norm_iteratedFDeriv_comp_left ?_ $ nat_le_infty m, hL, one_mul]
  apply ha.ordinary <;> assumption
  exact slowStage_smoothAt hf hq
  apply ha.blown <;> assumption
  exact .comp _ (by simpa using slowStage_smoothAt hf hq) $ by fun_prop
structure Coefficients where
  (axial phi pressure stressTheta stressAxial : ℕ → Inner → ℝ)
structure SmoothCoefficients (d : Coefficients) : Prop where
  axial : ∀ j, Sm $ d.axial j
  phi : ∀ j, Sm $ d.phi j
  pressure : ∀ j, Sm $ d.pressure j
  stressTheta : ∀ j, Sm $ d.stressTheta j
  stressAxial : ∀ j, Sm $ d.stressAxial j
def globalRadialDomain : RadialDomain := ⟨univ, isOpen_univ, by simp⟩
section
variable {f : Inner → ℝ} (hf : Sm f)
include hf
theorem average_smooth :
    Sm $ average f :=
  contDiffOn_univ.mp $ ProfileHistories.average_smooth (D := globalRadialDomain) hf.contDiffOn
theorem primitive_smooth :
    Sm $ primitive f :=
  contDiffOn_univ.mp $ ProfileHistories.primitive_smooth (D := globalRadialDomain) hf.contDiffOn
theorem partialX_primitive :
    partialX (primitive f) = f :=
  funext fun w ↦ radialPartial_primitive (D := globalRadialDomain) hf.contDiffOn trivial
end
def coefficientBundle (C : ℝ) (d : Coefficients) (j : ℕ) (w : Inner) : Fin 7 → ℝ :=
  ![average (d.axial j) w,
    -C⁻¹ * primitive (d.phi j) w,
    d.pressure j w, d.stressTheta j w, d.stressAxial j w, d.axial j w, d.phi j w]
theorem coefficientBundle_smooth {d} (hd : SmoothCoefficients d)
    C j : Sm $ coefficientBundle C d j := by
  have := primitive_smooth $ hd.phi j
  cases hd
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  all_goals simp [coefficientBundle, average_smooth, *]
  fun_prop
def bundleComponent C d i :=
  fun j w ↦ coefficientBundle C d j w i
theorem bundleComponent_smooth {d} (hd : SmoothCoefficients d)
    C i j : Sm $ bundleComponent C d i j :=
  contDiff_pi.mp (coefficientBundle_smooth hd C j) i
theorem admissible_component {a h C d}
    (hd : SmoothCoefficients d) {K}
    (ha : AdmissibleScales h (coefficientBundle C d) K a) i :
    AdmissibleScales h (bundleComponent C d i) K a := by
  apply ha.map (coefficientBundle_smooth hd C) $ .proj i
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  simpa using norm_le_pi_norm v i
section
variable (a) (h C : ℝ) (d : Coefficients)
def streamFactor :=
  physicalProfile a h (-A h) $ bundleComponent C d 0
def swirlPotential :=
  physicalProfile a h (1 / 2 - A h) $ bundleComponent C d 1
def baseVelocity
  :=
  velocity (streamFactor a h C d) $ swirlPotential a h C d
def basePressure :
    PressureField := fun z ↦
  physicalProfile a h (-2 * A h) (bundleComponent C d 2)
    $ profilePoint z.1 z.2
def baseStressTheta :=
  physicalProfile a h (-A h - 1 / 2) $ bundleComponent C d 3
def baseStressAxial :=
  physicalProfile a h (-A h - 1 / 2) $ bundleComponent C d 4
end
section
variable {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
include hh hh1
theorem physicalUncutPrefix_eq_finiteProfile b f J (hp : p.1 < 1) :
    physicalUncutPrefix h b f J p = finiteProfile J h b f p := by
  unfold physicalUncutPrefix finiteProfile pullback slowOrder
  simp [uncutPrefix_eq_sum, mul_sum, rpow_add $ q_pos hh hh1 hp]
  ring_nf
theorem physicalUncutPrefix_smoothAt {f : ℕ → Inner → V} (hf : ∀ j, Sm $ f j) b J (hp : p.1 < 1) : SmAt (physicalUncutPrefix h b f J) p :=
  have hc := physicalChart_smoothAt hh hh1 hp
  have h0 := physicalChart_positive hh hh1 hp
  (hc.fst.rpow_const_of_ne h0.ne').smul $ (((hf 0).comp contDiff_snd).contDiffAt.add $ .sum fun j _ ↦ positiveCoefficient_smoothAt hf h0).comp p hc
end
theorem partialX_swirl_primitive {f} (hf : Sm f) C :
    partialX (-C⁻¹ * primitive f ·) =
      (-C⁻¹ * f ·) := by
  funext w
  simp [partialX, fderiv_const_mul ((primitive_smooth hf).diff _), ← congrFun (partialX_primitive hf) w]
section
variable {h : ℝ} {d : Coefficients} (ha : StrictMono a) (hh : 0 < h) (hh1 : h < 1 / 2) (hd : SmoothCoefficients d) (C : ℝ)
include ha hh hh1
theorem partialS_physicalProfile (hf : ∀ j, Sm $ f j) (hp : p.1 < 1) :
    partialS (physicalProfile a h b f) p =
      physicalProfile a h (b - 1) (partialX $ f ·) p := by
  apply ((physicalProfile_smoothAt ha hh hh1 hf b hp).diffAt.hasFDerivAt.comp_hasDerivAt _ $ (hasDerivAt_const _ _).prodMk $ (hasDerivAt_id _).prodMk $ hasDerivAt_const _ _).unique
  have hq := q_pos hh hh1 hp
  let e2 := q h p
  have H X eta : HasDerivAt (fun x ↦ slowSum a h f (e2, x, eta)) (slowSum a h (partialX $ f ·) (e2, X, eta)) X := by
    choose N hN using scaledCutoffs_zero_on_common_neighborhood (realScales_tendsto ha) hq
    have hs (f : ℕ → Inner → ℝ) w : slowSum a h f (e2, w) = f 0 w + ∑ j ∈ range N, slowStage a h f j (e2, w) :=
      congrArg (f 0 w + ·) $ tsum_eq_sum fun j hj ↦ by simp [hN j (by simp_all) e2 $ half_lt_self hq]
    have hd j := radial_deriv ((hf j).contDiffAt (x := (X, eta)))
    simp [hs]
    exact (hd 0).add $ .fun_sum fun j _ ↦ by
      cases j
      all_goals simp [slowStage, hasDerivAt_const]
      exact ((hd _).const_mul _).const_mul _
  apply (((H (X h p) $ eta h p).comp p.2.1 $ (hasDerivAt_id _).div_const e2).const_mul $ e2 ^ b).congr_deriv
  simp [physicalProfile, rpow_sub_one hq.ne', SimilarityProfile.inner]
  ring
attribute [local simp] slowSum ite_apply mul_add
include hd
section
variable (ht : t < 1)
include ht
theorem stream_df x : DfAt (streamFactor a h C d) (profilePoint t x) ∧ DfAt (swirlPotential a h C d) (profilePoint t x) := by
  constructor
  all_goals exact (physicalProfile_smoothAt ha hh hh1 (bundleComponent_smooth hd C _) _ ht).diffAt
theorem baseVelocity_axial x :
    baseVelocity a h C d (t, x) 2 =
      physicalProfile a h (-A h) d.axial (profilePoint t x) := by
  let p := profilePoint t x
  let F y := y.2.1 * streamFactor a h C d y
  choose hH hK using stream_df ha hh hh1 hd C ht x
  rw [baseVelocity, velocity_two hH hK]
  trans partialS F p
  all_goals unfold partialS rDeriv
  rw [(hasFDerivAt_snd.fst.fun_mul hH.hasFDerivAt).fderiv]
  simp
  exact add_comm _ _
  rw [(show F =ᶠ[𝓝 p] physicalProfile a h (1 - A h) (primitive $ d.axial ·) by
      filter_upwards [continuousAt_fst.eventually $ Iio_mem_nhds ht] with y hy
      have hq := q_pos hh hh1 hy
      unfold F streamFactor physicalProfile
      simp [primitive_eq_mul_average, ← tsum_mul_left, SimilarityProfile.inner]
      rw [sub_eq_add_neg, rpow_add hq, rpow_one]
      unfold X
      field_simp
      rfl).fderiv_eq]
  apply (partialS_physicalProfile ha hh hh1 (primitive_smooth $ hd.axial ·) ht).trans
  simp_rw [partialX_primitive $ hd.axial _]
  aesop
end
theorem partialS_swirlPotential (hp : p.1 < 1) :
    partialS (swirlPotential a h C d) p =
      -C⁻¹ * physicalProfile a h (-A h - 1 / 2) d.phi p := by
  rw [swirlPotential, partialS_physicalProfile ha hh hh1 (bundleComponent_smooth hd C 1) hp]
  unfold bundleComponent coefficientBundle physicalProfile
  simp [-neg_mul, partialX_swirl_primitive (hd.phi _) C, ← tsum_mul_left]
  ring_nf
end
def cartesianChart h (z : SpaceTime) :=
  physicalChart h $ profilePoint z.1 z.2
section
variable (a)
def normalizedSwirl h C (d : Coefficients)
    (y : Chart) := sqrt (2 * y.2.1) / C * slowSum a h d.phi y
end
def leadingSwirl C (d : Coefficients) w :=
  sqrt (2 * w.1) / C * d.phi 0 w
theorem normalized_tangential_bounds {h C lo hi}
    (hh : 0 < h) (hlo : 0 < lo) {d} (hd : SmoothCoefficients d)
    (ha : AdmissibleScales h (coefficientBundle C d) (innerBox lo hi) a) m :
    ∃ B, 0 < B ∧ ∀ q, 0 < q → q ≤ 1 → ∀ w ∈ innerBox lo hi,
      ‖blownJet m (fun y ↦ normalizedSwirl a h C d y - leadingSwirl C d y.2) (q, w)‖ ≤
        B * q ^ (2 * h) ∧
      ‖blownJet m (fun y ↦ slowSum a h d.axial y - d.axial 0 y.2) (q, w)‖ ≤
        B * q ^ (2 * h) := by
  have hR : SmOn (fun y : Chart ↦ sqrt (2 * y.2.1) / C) slowPositiveTime := by
    unfold SmOn slowPositiveTime
    fun_prop (disch := grind)
  have hK := innerBox_isCompact lo hi
  choose A hA hAb using compact_jet_bound slowPositiveTime_isOpen hR (isCompact_singleton.prod hK) (fun _ hy ↦ lt_of_lt_of_le hlo hy.2.1.1) m
  choose B hB hBb using normalized_correction_bound hh hd.phi hK $ admissible_component hd ha 6
  choose E hE hEb using normalized_correction_bound hh hd.axial hK (admissible_component hd ha 5) m
  choose S hS hSb using finite_prefix_ub B 0 m
  use 2 ^ m * A * S + E, by positivity
  intro q hq hq1 w hw
  constructor
  unfold normalizedSwirl leadingSwirl
  simp only [← mul_sub]
  apply le_trans (smul_jet_bound_at
    (hR.contDiffAt_open slowPositiveTime_isOpen $ lt_of_lt_of_le hlo hw.1.1)
    (((slowSum_smoothAt ha.strictMono hd.phi h $ by simpa).sub ((hd.phi 0).comp contDiff_snd).contDiffAt).comp _ (by fun_prop)) le_rfl (hAb (1, w) ⟨rfl, hw⟩) fun j hj ↦ le_trans (hBb j q hq hq1 w hw) $ by grw [hSb j hj])
  rw [← mul_assoc]
  bound
  grw [hEb q hq hq1 w hw]
  bound
section
variable (ha : StrictMono a) {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {d : Coefficients} (hd : SmoothCoefficients d) (C : ℝ)
include ha hh hh1 hd
theorem baseVelocity_smooth :
    SmOn (baseVelocity a h C d) $ Iio 1 ×ˢ univ :=
  contDiffOn_spatialCurl (contDiffOn_potential (physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 0) _) $ physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 1) _) $ by simp
variable (ht : t < 1)
include ht
theorem baseVelocity_divergence_zero x :
    spatialDivergence (baseVelocity a h C d) t x = 0 :=
  spatialDivergence_spatialCurl_on ((contDiffOn_potential (physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 0) _) $ physicalProfile_smoothOn ha hh hh1 (bundleComponent_smooth hd C 1) _).of_le $ nat_le_infty 2) ht x
theorem angularMoment_eq_normalizedSwirl x :
    -x 1 * baseVelocity a h C d (t, x) 0 + x 0 * baseVelocity a h C d (t, x) 1 =
      sqrt (2 * radialEnergy x) *
        (cartesianChart h (t, x)).1 ^ (-A h) *
          normalizedSwirl a h C d (cartesianChart h (t, x)) := by
  choose hH hK using stream_df ha hh hh1 hd C ht x
  rw [baseVelocity, velocity_zero hH hK, velocity_one hH hK, partialS_swirlPotential ha hh hh1 hd C ht]
  have hs := mul_nonneg zero_le_two $ radialEnergy_nonneg x
  unfold normalizedSwirl cartesianChart physicalProfile profilePoint
  simp only [physicalChart_eq, SimilarityProfile.inner, X, smul_eq_mul, mul_div_assoc', sqrt_div hs]
  rw [rpow_sub $ q_pos hh hh1 ht, ← sqrt_eq_rpow]
  grind [radialEnergy]
end
theorem powered_fixed_prefix_bound {h} (hh : 0 < h) {f : ℕ → Inner → V} (hh1 : h < 1 / 2)
 (hf : ∀ j, ContDiff ℝ ∞ $ f j) lo hi b
    (ha : AdmissibleScales h f (innerBox lo hi) a) J M (hMJ : M ≤ J + 3) :
    ∃ δ C, 0 < δ ∧ 0 < C ∧ ∀ m ≤ M, ∀ p : Chart, p.1 < 1 →
      (physicalChart h p).1 < δ → (physicalChart h p).2.1 ∈ Icc lo hi →
      ‖iteratedFDeriv ℝ m
        (fun y ↦ physicalProfile a h b f y - physicalUncutPrefix h b f J y) p‖ ≤
          C * (physicalChart h p).1 ^ (h * (J + 1) + b - 2 * M) := by
  choose δ hdq hpre using partialPotential_eventuallyEq_uncut _ fst (positiveCoefficient h f) $ J + 1
  choose Be hBe hBeb using (physical_homogeneous_derivative_bound (mul_pos two_pos hh) (by linarith) lo hi ·
    (xLift_contDiffOn.prodMk $ etaLift_contDiffOn _)
    fun _ hr _ hy ↦ Prod.ext (xLift_homogeneous _ hr) $ etaLift_homogeneous _ hr hy)
  choose A hA hAb using fun b m ↦ physical_homogeneous_derivative_bound (mul_pos two_pos hh) (by linarith) lo hi m
    (powerLift_contDiffOn b) fun _ hr _ ↦ powerLift_homogeneous _ b hr
  choose D hD hDb using finite_prefix_ub (fun i ↦ A 1 i + Be i) 1 M
  choose E hE hEb using finite_prefix_ub (fun m ↦ ∑ i ∈ range _, m.choose i * A b i * (m - i).factorial * D ^ (m - i)) 1 M
  use min δ 1, E, by positivity, by positivity
  intro m hm p hp hsmall hX
  let q := (physicalChart h p).1
  have hq := physicalChart_positive hh hh1 hp
  have hq1 : q ≤ 1 := by grind
  let F := positiveSum a h f - DiagonalJetBounds.uncutPrefix (positiveCoefficient h f) (J + 1)
  have hc := physicalChart_smoothAt hh hh1 hp
  have hfs : SmAt F _ := (positiveSum_smoothAt ha.strictMono hf h hq).sub $ .sum fun j _ ↦ positiveCoefficient_smoothAt hf hq
  unfold physicalProfile physicalUncutPrefix slowSum uncutPrefix
  simp only [← smul_sub, add_sub_add_left_eq_sub]
  apply le_trans (norm_iteratedFDeriv_bilinear_le_at (ContinuousLinearMap.lsmul ℝ ℝ) (hc.fst.rpow_const_of_ne hq.ne') (hfs.comp p hc) _)
  grw [ContinuousLinearMap.opNorm_lsmul_le, one_mul, ← hEb m hm, sum_mul]
  apply sum_le_sum
  intro i hi
  have := hA b i
  apply le_of_le_of_eq (mul_le_mul (mul_le_mul_of_nonneg_left (show _ ≤ A b i * q ^ (b - i) from hAb b i p hp hq1 hX) $ by positivity)
    (comp_jet_bound_at hc hfs (C := q ^ (h * (J + 1) - 2 * M + m)) (B := D / q) (fun k hk ↦ by
      rw [← ((show _ =ᶠ[𝓝 _] F from EventuallyEq.rfl.sub (hpre _ continuousAt_fst $ by grind)).iteratedFDeriv ℝ k).self_of_nhds]
      apply le_trans (by simpa [partialPotential, Pi.sub_def] using norm_tsum_sub_prefix_jet_le (eventually_zero_tail (realScales_tendsto ha.strictMono) continuousAt_fst hq _) (fun j ↦ slowStage_smoothAt hf hq) _ (Nat.mono_cast.const_mul hh.le) k q hq hq1 J k fun j hj ↦ ha.ordinary j (by omega) k (by omega) q hq hq1 _ $ physicalChart_inner_mem hh hh1 hp hX)
      grw [mul_le_of_le_one_left (by positivity) $ by bound]
      exact rpow_le_rpow_of_exponent_ge hq hq1 $ by linarith [show (k : ℝ) + m ≤ 2 * M by norm_cast; omega]) fun k hk hki ↦ by
        rw [iteratedFDeriv_prodMk hc.fst hc.snd $ nat_le_infty k, opNorm_prod, div_pow,
          div_eq_mul_inv, ← rpow_natCast q, ← rpow_neg hq.le]
        refine max_le (le_trans (by simpa [physicalChart, physicalQ, comp_def, powerLift, inverseCoordinates] using hAb 1 k p hp hq1 hX) ?_) $ le_trans (hBeb k p hp hq1 hX) ?_
        all_goals gcongr ?_ * ?_
        any_goals linarith [hA 1 k, hBe k, le_trans (hDb k $ by omega) $ le_self_pow₀ hD (n := k) $ by omega]
        all_goals bound)
    (norm_nonneg _) $ by positivity)
  simp only [q, rpow_sub hq, rpow_add hq, rpow_natCast, div_pow, pow_sub₀ _ hq.ne' $ mem_range_succ_iff.1 hi]
  field_simp
end SlowBorelBase
end NavierStokes
end
