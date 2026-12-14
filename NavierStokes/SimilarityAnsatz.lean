import PDE.Evolution.AxisymmetricResidual
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.MeanValue

/-!
# The self-similar blowup ansatz

Exponent algebra `A = 1/2 + h`, `D = 1/2 − h` of the self-similar ansatz, the properties a
periodic blowup candidate must satisfy, loop moments and pulse growth rates, wave phases in slow
coordinates, inverse similarity coordinates, disjoint slot rectangles under the toral cover,
Gaussian pulse envelopes, and the similarity profile with its time/axis operators. This is the
root of the Navier–Stokes construction; all ansatz-independent analysis lives in `PDE`.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Function MeasureTheory Classical Fin Real
open Set hiding pi
open Filter hiding pi
-- === NavierStokes.CoordinateAlgebra ===
namespace CoordinateAlgebra
variable (q h η X : ℝ)
def A := 1 / 2 + h
def D := 1 / 2 - h
def d := 1 - η ^ 2
def L := 1 - 2 * h * η ^ 2
theorem L_pos {h η} (hh0 : 0 ≤ h) (hh : h < 1 / 2)
    (heta : η ^ 2 ≤ 1) : 0 < L h η := by
  unfold L
  nlinarith
def xTime := X / (q * L h η)
def qAxial := 2 * η * q / (q ^ D h * L h η)
def etaAxial := d η / (q ^ D h * L h η)
variable (b h η X F FX Feta : ℝ)
def timeCoeff :=
  (-b * F + D h * η * Feta + X * FX) / L h η
def axialCoeff :=
  (2 * η * b * F + d η * Feta - 2 * η * X * FX) / L h η
end CoordinateAlgebra
-- === NavierStokes.LoopMoments ===
namespace LoopMoments
variable (a v t : ℝ)
def phaseDensity := a * (1 + t ^ 2) / v
def loopA := v / (1 + t ^ 2)
def loopC := v * t / (1 + t ^ 2)
theorem one_add_sq_pos : 0 < 1 + t ^ 2 := by
  positivity
theorem loop_slope (hv : v ≠ 0) : loopC v t / loopA v t = t := by
  unfold loopC loopA
  field_simp
end LoopMoments
-- === NavierStokes.ProblemStatement ===
section
namespace ProblemStatement
variable {V : Type*}
variable (u : VelocityField) (p : PressureField) (t : ℝ) (x : Space)
structure CandidateProperties (f : VelocityField) : Prop where
  velocity_smooth : ContDiffOn ℝ ∞ u preSingularDomain
  pressure_smooth : ContDiffOn ℝ ∞ p preSingularDomain
  force_smooth : ContDiffOn ℝ ∞ f futureDomain
  velocity_periodic : UnitSpatialPeriodsOn (Ico 0 1) u
  pressure_periodic : UnitSpatialPeriodsOn (Ico 0 1) p
  force_periodic : UnitSpatialPeriodsOn (Ici 0) f
  zero_initial_velocity : ∀ x, u (0, x) = 0
  force_time_support : CompactFutureTimeSupport f
  divergence_free : ∀ t ∈ Ico 0 1, ∀ x, spatialDivergence u t x = 0
  navier_stokes : ∀ t ∈ Ioo 0 1, ∀ x,
    navierStokesResidual u p t x = f (t, x)
end ProblemStatement
end
open ProblemStatement
-- === NavierStokes.PulseGrowth ===
namespace PulseGrowth
def netGrowth lam u s :=
  lam / sqrt (1 + s ^ 2) -
    lam * (1 + s ^ 2) / ((1 + u ^ 2) * sqrt (1 + u ^ 2))
theorem dampingDenominator_pos u :
    0 < (1 + u ^ 2) * sqrt (1 + u ^ 2) :=
  by positivity
def slotMagnitude (u ell v : ℝ) := u / 2 + u * v / ell
end PulseGrowth
namespace PhaseCalculus
abbrev Vec3 := EuclideanSpace ℝ $ Fin 3
def eR : WavePoint := (((1, (0, 0)), 0), 0)
def eZ : WavePoint := (((0, (0, 1)), 0), 0)
def eT : WavePoint := (((0, (1, 0)), 0), 0)
def eTheta : WavePoint := (0, 1)
def eV : WavePoint := ((0, (0, 1)), 0)
variable (F : SlowPoint → ℝ) (s : SlowPoint)
def slowR := rDeriv F s (1, (0, 0))
def slowZ := rDeriv F s (0, (0, 1))
def slowT := rDeriv F s (0, (1, 0))
variable (ε p pz x0 : ℝ) (F G : SlowPoint → ℝ)
def phase (q : WavePoint) :=
  p * q.2 + pz / ε * q.1.1.2.2 + x0 * q.1.1.1 -
    q.1.2.2 * (p * F q.1.1 + pz * G q.1.1)
theorem fderiv_phase_apply {F G q} w (hF : DfAt F q.1.1) (hG : DfAt G q.1.1) :
    fderiv ℝ (phase ε p pz x0 F G) q w =
      p * w.2 + pz / ε * w.1.1.2.2 + x0 * w.1.1.1 -
        (w.1.2.2 * (p * F q.1.1 + pz * G q.1.1) +
          q.1.2.2 * (p * fderiv ℝ F q.1.1 w.1.1 + pz * fderiv ℝ G q.1.1 w.1.1)) := by
  unfold phase
  simp (disch := fun_prop) [fderiv_fun_sub, fderiv_fun_add, fderiv_fun_mul, fderiv.fst, fderiv.snd, fderiv_fun_comp]
  ring
def phaseNormal (z : SlowPoint × ℝ) : Vec3 :=
  !₂[x0 - z.2 * (p * slowR F z.1 + pz * slowR G z.1), p / z.1.1,
    pz - ε * z.2 * (p * slowZ F z.1 + pz * slowZ G z.1)]
variable (s : SlowPoint)
def normalSlotDerivative : Vec3 :=
  !₂[-(p * slowR F s + pz * slowR G s), 0,
    -ε * (p * slowZ F s + pz * slowZ G s)]
theorem hasDerivAt_phaseNormal_slot ε p pz x0 v F G s :
    HasDerivAt (fun w ↦ phaseNormal ε p pz x0 F G (s, w))
      (normalSlotDerivative ε p pz F G s) v :=
  (((hasDerivAt_id v).smul_const _).const_add !₂[x0, p / s.1, pz]).congr_deriv (one_smul ℝ _) |>.congr_of_eventuallyEq $ .of_forall fun w ↦ by
    ext i
    fin_cases i
    all_goals simp [phaseNormal, normalSlotDerivative]
    all_goals ring
theorem vec3_norm_sq (w : Vec3) :
    ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, sum_univ_three]
end PhaseCalculus
-- === NavierStokes.SimilarityCoordinates ===
namespace SimilarityCoordinates
variable (a : ℝ) (p : R2) (z q : ℝ)
def forwardScalar := q - z ^ 2 * q ^ a
def scalarSlope := 1 - z ^ 2 * a * q ^ (a - 1)
variable {a p z q}
theorem forwardScalar_factor (hq : 0 < q) a z :
    forwardScalar a z q = q ^ a * (q ^ (1 - a) - z ^ 2) := by
  simp_all [forwardScalar, mul_sub, ← rpow_add]
  ring
variable (a p) in
def forwardMap : R2 :=
  (forwardScalar a p.2 p.1, p.2)
def triangularEquiv {m : ℝ} (b : ℝ) (hm : m ≠ 0) : R2 ≃L[ℝ] R2 where
  toFun v := (m * v.1 + b * v.2, v.2)
  invFun w := ((w.1 - b * w.2) / m, w.2)
  left_inv := by
    grind
  right_inv := by
    grind
  map_add' := by
    simp
    grind
  map_smul' := by
    simp
    grind
section
variable (a) (hp : 0 < p.1)
include hp
theorem forwardMap_smooth :
    SmAt (forwardMap a) p := by
      unfold SmAt forwardMap forwardScalar
      fun_prop (disch := positivity)
theorem forwardMap_hasFDerivAt
    (hm : 0 < scalarSlope a p.2 p.1) :
    HasFDerivAt (forwardMap a)
      (triangularEquiv (-2 * p.2 * p.1 ^ a) hm.ne' :
        R2 →L[ℝ] R2) p := by
  apply ((hasFDerivAt_fst.sub $ (hasFDerivAt_snd.pow 2).mul $ hasFDerivAt_fst.rpow_const $ .inl hp.ne').prodMk hasFDerivAt_snd).congr_fderiv
  unfold triangularEquiv scalarSlope
  ext
  all_goals simp
  all_goals ring
end
theorem scalarSlope_pos_of_nonneg (ha : 0 ≤ a) (ha1 : a < 1) (hq : 0 < q)
    (hf : 0 ≤ forwardScalar a z q) : 0 < scalarSlope a z q := by
  unfold scalarSlope forwardScalar at *
  rw [rpow_sub_one hq.ne']
  field_simp
  nlinarith

theorem forwardScalar_lt_of_slope (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hq : 0 < q) (hm : 0 < scalarSlope a z q) (hqr : q < r) :
    forwardScalar a z q < forwardScalar a z r := by
  have h := rpow_one_add_le_one_add_mul_self (s := r / q - 1)
    (by linarith [div_pos (hq.trans hqr) hq]) ha ha1
  simp [div_rpow (hq.trans hqr).le hq.le, scalarSlope, rpow_sub_one hq.ne', forwardScalar] at *
  field_simp at h hm
  nlinarith

end SimilarityCoordinates

namespace PositiveRepresentatives
open SimilarityCoordinates
variable {a : ℝ} {p : R2}
section
variable (a)
def stableSource : Set $ R2 :=
  {p | 0 < p.1 ∧ 0 < scalarSlope a p.2 p.1}
def stableTarget := forwardMap a '' stableSource a
def stableInverse p := by
  classical
  exact if hp : p ∈ stableTarget a then choose hp else (1, p.2)
end
theorem stableSource_open : IsOpen $ stableSource a :=
  ContinuousOn.isOpen_inter_preimage (continuousOn_of_forall_continuousAt fun p hp ↦ by unfold scalarSlope
                                                                                        fun_prop (disch := exact .inl $ ne_of_gt hp)) (isOpen_lt continuous_const continuous_fst) isOpen_Ioi
section
theorem stableInverse_spec (hp : p ∈ stableTarget a) :
    stableInverse a p ∈ stableSource a ∧ forwardMap a (stableInverse a p) = p := by
  simp [stableInverse]
  grind
variable (ha : 0 ≤ a) (ha1 : a ≤ 1)
include ha ha1
theorem stableInverse_forwardMap
 (hp : p ∈ stableSource a) : stableInverse a (forwardMap a p) = p := by
  have hs := stableInverse_spec ⟨p, hp, rfl⟩
  exact (show InjOn (forwardMap a) (stableSource a) by
      rintro ⟨q, z⟩ hq ⟨r, w⟩ hr he
      rcases Prod.ext_iff.1 he with ⟨hf, rfl⟩
      exact Prod.ext (le_antisymm (le_of_not_gt fun h ↦ (forwardScalar_lt_of_slope ha ha1 hr.1 hr.2 h).ne' hf) $ le_of_not_gt fun h ↦ (forwardScalar_lt_of_slope ha ha1 hq.1 hq.2 h).ne hf) rfl) hs.1 hp hs.2
theorem stableInverse_smoothAt
    {p} (hp : p ∈ stableTarget a) : SmAt (stableInverse a) p := by
  rcases hp with ⟨q, hq, rfl⟩
  have hsm := forwardMap_smooth a hq.1
  have hder := forwardMap_hasFDerivAt a hq.1 hq.2
  exact (hsm.to_localInverse hder $ by simp).congr_of_eventuallyEq $
    (hsm.hasStrictFDerivAt' hder $ by simp).localInverse_unique $
      eventually_of_mem (stableSource_open.mem_nhds hq) fun _ ↦ stableInverse_forwardMap ha ha1
end
theorem stableTarget_open (a : ℝ) : IsOpen $ stableTarget a :=
  isOpen_iff_mem_nhds.mpr fun _ ⟨p, hp, h⟩ ↦ h ▸ ((forwardMap_smooth a hp.1).hasStrictFDerivAt' (forwardMap_hasFDerivAt a hp.1 hp.2) $ by simp).map_nhds_eq_of_equiv ▸ image_mem_map (stableSource_open.mem_nhds hp)
end PositiveRepresentatives

namespace SimilarityCoordinates
open PositiveRepresentatives
variable {a z q : ℝ} {p : R2}

def coordinateQ (a : ℝ) (p : R2) :=
  (stableInverse a p).1
def coordinateEta a (p : R2) :=
  p.2 / coordinateQ a p ^ ((1 - a) / 2)
def coordinateX a s p := s / coordinateQ a p
theorem coordinateQ_stable_spec (hp : p ∈ stableTarget a) :
    0 < coordinateQ a p ∧ forwardScalar a p.2 (coordinateQ a p) = p.1 := by
  obtain ⟨h, e⟩ := stableInverse_spec hp
  exact ⟨h.1, congrArg Prod.snd e ▸ congrArg Prod.fst e⟩

variable (ha : 0 < a) (ha1 : a < 1) (hp : 0 < p.1)
include ha ha1 hp
theorem positive_mem_stableTarget : p ∈ stableTarget a := by
  have ht : Tendsto (forwardScalar a p.2) atTop atTop :=
    ((tendsto_rpow_atTop ha).atTop_mul_atTop₀ $
      (tendsto_rpow_atTop $ sub_pos.2 ha1).atTop_add tendsto_const_nhds).congr' $
        (eventually_gt_atTop 0).mono fun q hq ↦ (forwardScalar_factor hq _ _).symm
  have h0 : forwardScalar a p.2 0 < p.1 := by simpa [forwardScalar, zero_rpow ha.ne'] using hp
  obtain ⟨q, hq, he⟩ := intermediate_value_Ioi
    (by unfold forwardScalar
        fun_prop (disch := positivity)) ht h0
  exact ⟨(q, p.2), ⟨hq, scalarSlope_pos_of_nonneg ha.le ha1 hq (he ▸ hp.le)⟩, Prod.ext he rfl⟩
theorem coordinateQ_spec :
    0 < coordinateQ a p ∧ forwardScalar a p.2 (coordinateQ a p) = p.1 :=
  coordinateQ_stable_spec (positive_mem_stableTarget ha ha1 hp)
theorem eq_coordinateQ (hq : 0 < q) (he : forwardScalar a p.2 q = p.1) : q = coordinateQ a p := (congrArg Prod.fst ((Prod.ext he rfl : forwardMap a (q, p.2) = p) ▸
    stableInverse_forwardMap ha.le ha1.le (⟨hq, scalarSlope_pos_of_nonneg ha.le ha1 hq (he ▸ hp.le)⟩))).symm
theorem coordinateQ_smooth : SmAt (coordinateQ a) p :=
  (stableInverse_smoothAt ha.le ha1.le (positive_mem_stableTarget ha ha1 hp)).fst

theorem coordinateEta_smooth : SmAt (coordinateEta a) p := by
  have := (coordinateQ_spec ha ha1 hp).1
  have := coordinateQ_smooth ha ha1 hp
  unfold coordinateEta SmAt
  fun_prop (disch := positivity)
omit ha ha1 hp in
theorem tau_coordinate_identity_of_spec
    (hq : 0 < coordinateQ a p) (he : forwardScalar a p.2 (coordinateQ a p) = p.1) :
    coordinateQ a p * (1 - coordinateEta a p ^ 2) = p.1 := by
  simp [coordinateEta, div_pow, ← rpow_mul_natCast hq.le, rpow_sub hq]
  grind [forwardScalar]

theorem tau_coordinate_identity :
    coordinateQ a p * (1 - coordinateEta a p ^ 2) = p.1 :=
  tau_coordinate_identity_of_spec (coordinateQ_spec ha ha1 hp).1 (coordinateQ_spec ha ha1 hp).2
theorem coordinateEta_abs_lt_one : |coordinateEta a p| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]
  nlinarith [tau_coordinate_identity ha ha1 hp, (coordinateQ_spec ha ha1 hp).1]
theorem coordinateQ_hasDerivAt {c : ℝ → R2} : HasDerivAt c c' s → c s = p →
    HasDerivAt (coordinateQ a $ c ·) ((c'.1 + 2 * p.2 * coordinateQ a p ^ a * c'.2) / (1 - a * coordinateEta a p ^ 2)) s := by
  rintro hc rfl
  obtain ⟨hq, hF⟩ := coordinateQ_spec ha ha1 hp
  have hd := HasFDerivAt.of_local_left_inverse
    ((coordinateQ_smooth ha ha1 hp).continuousAt.prodMk continuousAt_snd)
    (forwardMap_hasFDerivAt (p := (coordinateQ a (c s), (c s).2)) a hq $
      scalarSlope_pos_of_nonneg ha.le ha1 hq (hF ▸ hp.le)) $
    (continuousAt_fst.eventually $ Ioi_mem_nhds hp).mono fun y hy ↦
      Prod.ext (coordinateQ_spec ha ha1 hy).2 rfl
  apply (hd.fst.comp_hasDerivAt s hc).congr_deriv
  change ((c'.1 - (-2 * (c s).2 * coordinateQ a (c s) ^ a) * c'.2) / _) = _
  simp [scalarSlope, coordinateEta, div_pow, ← rpow_mul_natCast hq.le, rpow_sub hq]
  congr 1
  field_simp
end SimilarityCoordinates
-- === NavierStokes.SlotGeometry ===
namespace SlotGeometry
open ContinuousLinearMap
def cover : LinR Plane Plane :=
  (3 • fst ℝ ℝ ℝ + snd ℝ ℝ ℝ).prod
    $ fst ℝ ℝ ℝ + 5 • snd ℝ ℝ ℝ
@[simp] theorem cover_apply x :
    cover x = (3 * x.1 + x.2, x.1 + 5 * x.2) := by
  unfold cover
  simp
variable {x y : Plane} (m D : ℕ)
def indexMap (k : ℤ × ℤ) := (3 * k.1 + k.2, k.1 + 5 * k.2)
theorem cover_pow_lattice n (k : ℤ × ℤ) : (cover ^ n) (latticePoint k) = latticePoint (indexMap^[n] k) := by
  rw [FunLike.coe_pow_eq_iterate]
  exact ((show Semiconj latticePoint indexMap cover from fun k ↦ by
    ext <;> simp [latticePoint, indexMap]).iterate_right n k).symm
def denominator := (m + 1 : ℝ) * 6 ^ D
def center (i : Fin m) : Plane :=
  ((i.val + 1) / denominator m D, 0)
def liftedSupport level (slot : Set Plane) :=
  {Y | ∃ x ∈ slot, torusEq ((cover ^ level) Y) x}
def orientedRectangle (c a b : Plane) (r : ℝ) :=
  {x | ∃ ξ η, |ξ| ≤ r ∧ |η| ≤ r ∧ x = c + ξ • a + η • b}
theorem iz (h : |((k : ℤ) : ℝ)| < 1) : k = 0 := Int.abs_lt_one_iff.1 $ mod_cast h
theorem exists_oriented_slots a b :
    ∃ r, 0 < r ∧
      (∀ level n, n ≤ D → ∀ i j, 0 < n ∨ i ≠ j →
        Disjoint (liftedSupport level $ orientedRectangle (center m D i) a b $ 2 * r)
          (liftedSupport (level + n) $ orientedRectangle (center m D j) a b $ 2 * r)) ∧
      (∀ i,
        ∀ x ∈ orientedRectangle (center m D i) a b (2 * r),
        ∀ y ∈ orientedRectangle (center m D i) a b (2 * r),
          torusEq x y → x = y) := by
  choose ε he hball using NormedAddGroup.nhds_zero_basis_norm_lt.eventually_iff.1 $ show ∀ᶠ e : Plane × Plane in 𝓝 0, ‖e.1 - e.2‖ < 1 ∧ ∀ n ∈ Iic D, ∀ i j, 0 < n ∨ i ≠ j → ¬ torusEq ((cover ^ n) $ center m D i + e.1) (center m D j + e.2) by
    have hc i : let c := center m D i
      0 < c.1 ∧ 6 ^ D * c.1 < 1 ∧ c.2 = 0 := by
      unfold center denominator
      field_simp
      bound
    have hpos n i : let c := center m D i
      let y := (cover ^ n) c
      0 < y.1 ∧ 0 ≤ y.2 ∧ (0 < n → 0 < y.2) ∧ y.1 + y.2 ≤ 6 ^ n * c.1 := by
      induction n
      simp_all
      simp [pow_succ']
      grind
    exact (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const $ by simp).and $ (finite_Iic D).eventually_all.2 fun n hn ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ eventually_imp_distrib_left.2 fun hij ↦ ContinuousAt.eventually_mem (by fun_prop) $ (isClosed_range_intCast.prod isClosed_range_intCast).isOpen_compl.mem_nhds $ by
      rintro ⟨⟨k, hk⟩, l, hl⟩
      have := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) hn
      cases hc i
      cases hpos n i
      cases hc j
      simp only [Prod.snd_sub, Prod.fst_zero, Prod.snd_zero, add_zero] at *
      rcases iz $ abs_lt.2 ⟨by linarith, by nlinarith⟩ with rfl
      cases n
      simp at hk
      rcases iz $ abs_lt.2 ⟨by nlinarith, by nlinarith⟩ with rfl
      simp [center, denominator, eq_sub_iff_add_eq] at hk
      field_simp at hk
      simp_all [Fin.ext_iff]
      grind
  choose R hR0 hR using exists_pos_mul_lt he $ 2 * (‖a‖ + ‖b‖)
  have hr {c x} : x ∈ orientedRectangle c a b (2 * R) → ‖x - c‖ < ε := by
    rintro ⟨ξ, η, hxi, heta, rfl⟩
    simp [add_assoc]
    grw [norm_add_le]
    simp [norm_smul]
    nlinarith [norm_nonneg a, norm_nonneg b]
  exists R, hR0, fun level n hn i j hij ↦ disjoint_left.2 fun Y ⟨x, hx, hYx⟩ ⟨y, hy, hYy⟩ ↦ (@hball (_, _) $ max_lt (hr hx) (hr hy)).2 n hn i j hij ?_
  · rw [torusEq_iff_exists_latticePoint] at hYx hYy ⊢
    obtain ⟨k, hk⟩ := hYx
    obtain ⟨l, hl⟩ := hYy
    refine ⟨l - indexMap^[n] k, ?_⟩
    rw [map_sub, ← cover_pow_lattice, hk, hl, map_sub, add_comm level n, pow_add]
    simp
  rintro i x hx y hy ⟨⟨k, hk⟩, l, hl⟩
  have h := (@hball (_, _) $ max_lt (hr hx) (hr hy)).1
  simp at h
  rcases iz $ hk ▸ (norm_fst_le _).trans_lt h with rfl
  rcases iz $ hl ▸ (norm_snd_le _).trans_lt h with rfl
  simp at hk hl
  grind
end SlotGeometry
namespace SmoothCutoffs
variable {x a q : ℝ}
def timeSwitch t := 1 - scaledCutoff (4 / 3) t
theorem timeSwitch_eventually_one (ht : 3 / 4 < t) :
    timeSwitch =ᶠ[𝓝 t] fun _ ↦ 1 := by
  filter_upwards [scaledCutoff_eventually_zero $ (show 1 < 4 / 3 * t by linarith).trans_le $ le_abs_self _] with s hs
  unfold timeSwitch
  grind

end SmoothCutoffs
open SmoothCutoffs
-- === NavierStokes.SmoothLoop ===
namespace SmoothLoop
open Real (pi)
open LoopMoments
variable (t : Rfn) (c a m ρ v : ℝ) (f : Rfn)
theorem angular_rephasing_moments
    (ha : a ≠ 0) (hv : v ≠ 0) (ht : Continuous t) (hmean : angularMean t = m)
    (hvar : angularMean (fun θ ↦ (t θ - m) ^ 2) = ρ / a)
    (hspeed : v = a * (1 + m ^ 2) + ρ) :
    angularMean (phaseDensity a v $ t ·) = 1 ∧
      angularMean (fun θ ↦ phaseDensity a v (t θ) * loopA v (t θ)) = a ∧
      angularMean (fun θ ↦ phaseDensity a v (t θ) * loopC v (t θ)) = a * m := by
  and_intros
  rw [show (phaseDensity a v $ t ·) = fun θ ↦ a / v * ((t θ - m) ^ 2 + 2 * m * t θ + (1 - m ^ 2)) by
      ext
      unfold phaseDensity
      ring, angularMean_const_mul, angularMean_add, angularMean_add, angularMean_const_mul, angularMean_const, hvar, hmean]
  grind

  all_goals first
    | continuity
    | simp [phaseDensity, loopA, loopC]
      field_simp
      simp_all [angularMean_const, angularMean_const_mul]

variable (d : CircleDensity) (θ : ℝ)
variable (f : Rfn)
def densityOfTilt
    (ha : 0 < a) (hv : 0 < v) (ht : ContDiff ℝ ∞ t)
    (hperiodic : Periodic t $ 2 * pi)
    (hmean : angularMean t = m)
    (hvar : angularMean (fun θ ↦ (t θ - m) ^ 2) = ρ / a)
    (hspeed : v = a * (1 + m ^ 2) + ρ) : CircleDensity where
  rate θ := phaseDensity a v (t θ) / (2 * pi)
  smooth := by
    unfold phaseDensity Rfn at *
    fun_prop
  positive θ := by
    unfold phaseDensity
    positivity
  periodic := by simp_all
  integral_one := by
    simpa [angularMean] using (angular_rephasing_moments t a m ρ v ha.ne' hv.ne'
      ht.continuous hmean hvar hspeed).1
end SmoothLoop
open SpatialCurl
-- === NavierStokes.GaussianEnvelope ===
namespace GaussianEnvelope
open PulseGrowth intervalIntegral
def envelope (rate : Rfn) midpoint time :=
  exp $ ∫ x in midpoint..time, rate x
variable (lam u s ell time : ℝ)
def referenceSlope :=
  -lam * s / ((1 + s ^ 2) * sqrt (1 + s ^ 2)) -
    2 * lam * s / ((1 + u ^ 2) * sqrt (1 + u ^ 2))
def referenceMinSlope :=
  lam * u / ((1 + u ^ 2) * sqrt (1 + u ^ 2))
def referenceMaxSlope :=
  3 * lam * u / 2 + 3 * lam * u / ((1 + u ^ 2) * sqrt (1 + u ^ 2))
def referenceRate :=
  netGrowth lam u $ slotMagnitude u ell time
theorem hasDerivAt_referenceRate :
    HasDerivAt (referenceRate lam u ell)
      (referenceSlope lam u (slotMagnitude u ell time) * (u / ell)) time := .comp time (by
    have hp := (hasDerivAt_pow 2 $ slotMagnitude u ell time).const_add 1
    convert! ((hasDerivAt_const _ lam).div (hp.sqrt $ by positivity) $ by positivity).sub $ (hp.const_mul lam).div_const _ using 1
    unfold referenceSlope
    grind) $ by
      convert! (((hasDerivAt_id time).const_mul u).div_const ell).const_add _ using 1
      simp

variable {lam u ell time} (hlam : 0 < lam) (hu : 0 < u) (hell : 0 < ell) (ht : time ∈ Icc 0 ell)
include hu hell ht
theorem slotMagnitude_mem_interval :
    slotMagnitude u ell time ∈ Icc (u / 2) (3 * u / 2) := by
  unfold slotMagnitude
  cases ht
  constructor
  all_goals
    field_simp
    nlinarith
include hlam in
theorem reference_gaussian_bounds :
    exp (-(u * referenceMaxSlope lam u) * (time - ell / 2) ^ 2 / (2 * ell)) ≤
        envelope (referenceRate lam u ell) (ell / 2) time ∧
      envelope (referenceRate lam u ell) (ell / 2) time ≤
        exp (-(u * referenceMinSlope lam u) * (time - ell / 2) ^ 2 / (2 * ell)) := by
  have hdiff := fun x ↦ (hasDerivAt_referenceRate lam u ell x).differentiableAt
  set m := ell / 2
  set D := Icc 0 ell
  have hm : m ∈ D := by grind
  have key {g k} : Differentiable ℝ g → (∀ x ∈ interior D, k ≤ deriv g x) → g m = 0 → ∫ x in m..time, k * (x - m) ≤ ∫ x in m..time, g x := by
    intro hd hk h0
    have := hd.continuous
    have hlo := (convex_Icc 0 ell).mul_sub_le_image_sub_of_le_deriv this.continuousOn hd.differentiableOn hk
    rcases le_total time _ with htm | hmt
    simp only [integral_symm time]
    refine neg_le_neg $ integral_mono_on htm ?_ ?_ fun x hx ↦ by grind
    rotate_right
    refine integral_mono_on hmt ?_ ?_ fun x hx ↦ by grind
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hderiv : ∀ x ∈ interior D, deriv (referenceRate lam u ell) x ∈ Icc (-referenceMaxSlope lam u * (u / ell)) (-referenceMinSlope lam u * (u / ell)) := by
    intro x hx
    choose h1 h2 using slotMagnitude_mem_interval hu hell $ interior_subset hx
    rw [(hasDerivAt_referenceRate lam u ell x).deriv]
    unfold referenceSlope referenceMaxSlope referenceMinSlope
    set s := slotMagnitude u ell x
    have hn : 0 ≤ lam * s := by nlinarith
    have h3 := div_nonneg hlam.le (dampingDenominator_pos u).le
    constructor
    all_goals
      gcongr ?_ * _
      grind [mul_le_mul_of_nonneg_left h2 hlam.le, mul_le_mul_of_nonneg_left h2 h3, mul_le_mul_of_nonneg_left h1 h3, div_nonneg hn (dampingDenominator_pos s).le, div_le_self hn $ one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right $ sq_nonneg s) $ one_le_sqrt.2 $ le_add_of_nonneg_right $ sq_nonneg s]
  have h0 : referenceRate lam u ell m = 0 := by
    unfold referenceRate netGrowth slotMagnitude
    grind
  have h1 := key hdiff (hderiv · · |>.1) h0
  have h2 := key (.neg hdiff) (fun x hx ↦ by simpa using neg_le_neg (hderiv x hx).2) (by simpa)
  simp at h1 h2
  unfold envelope
  constructor
  all_goals gcongr
  linear_combination h1
  linear_combination h2
end GaussianEnvelope
-- === NavierStokes.SimilarityProfile ===
namespace SimilarityProfile
open CoordinateAlgebra SimilarityCoordinates
variable {h : ℝ}
abbrev D := CoordinateAlgebra.D
abbrev L := CoordinateAlgebra.L
section
variable (h : ℝ) (F : PhysicalProfile) (p : PhysicalPoint) (b : ℝ) (f : InnerProfile) (w : InnerPoint)
def q :=
  coordinateQ (2 * h) (1 - p.1, p.2.2)
def eta :=
  coordinateEta (2 * h) (1 - p.1, p.2.2)
def X : ℝ := p.2.1 / q h p
def inner : InnerPoint := (X h p, eta h p)
def T : ℝ :=
  timeCoeff b h w.2 w.1 (f w) (partialX f w) $ partialEta f w
def Z : ℝ :=
  axialCoeff b h w.2 w.1 (f w) (partialX f w) $ partialEta f w
def pullback p :=
  q h p ^ b * f (inner h p)
theorem D_eq : (1 - 2 * h) / 2 = D h := by
  ring_nf
  rfl
end
section
variable (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
include hh hh1 hp
theorem q_pos : 0 < q h p :=
  (coordinateQ_spec (by linarith) (by linarith) $ by simpa).1
theorem eta_sq_lt_one : eta h p ^ 2 < 1 :=
  (sq_lt_one_iff_abs_lt_one _).2 $ coordinateEta_abs_lt_one (by linarith) (by linarith) $ by simpa
theorem L_pos : 0 < L h (eta h p) :=
  CoordinateAlgebra.L_pos hh.le hh1 (eta_sq_lt_one hh hh1 hp).le
theorem q_smoothAt : SmAt (q h) p := (coordinateQ_smooth (by linarith) (by linarith) $ by simpa).comp p $ by fun_prop
theorem inner_smoothAt : SmAt (inner h) p := (contDiffAt_snd.fst.div (q_smoothAt hh hh1 hp) (q_pos hh hh1 hp).ne').prodMk
    $ (coordinateEta_smooth (by linarith) (by linarith) $ by simpa).comp p $ by fun_prop
end
variable {b : ℝ} {f : InnerProfile} {p : PhysicalPoint}
section
variable {n : ℕ∞} (hh : 0 < h) (hh1 : h < 1 / 2) (hp : p.1 < 1)
include hh hh1 hp
theorem pullback_smoothAt
    (hf : ContDiffAt ℝ n f $ inner h p) : ContDiffAt ℝ n (pullback h b f) p :=
  (((q_smoothAt hh hh1 hp).of_le $ by simp).rpow_const_of_ne (q_pos hh hh1 hp).ne').mul
    $ hf.comp p $ (inner_smoothAt hh hh1 hp).of_le $ by simp
theorem pullback_differentiableAt
    (hf : DfAt f $ inner h p) : DfAt (pullback h b f) p := ((q_smoothAt hh hh1 hp).diffAt.rpow_const
    $ .inl (q_pos hh hh1 hp).ne').mul
      $ hf.comp p $ (inner_smoothAt hh hh1 hp).diffAt
end
theorem fderiv_inner_apply f w v :
    rDeriv f w v = partialX f w * v.1 + partialEta f w * v.2 := by
  unfold partialX partialEta
  simp [mul_comm, ← smul_eq_mul, ← map_smul, ← map_add]

  simp
variable {w : InnerPoint} {m n}
theorem Z_smoothAt
    (hf : ContDiffAt ℝ 2 f w) (hL : L h w.2 ≠ 0) :
    ContDiffAt ℝ 1 (Z h b f) w := by
  have := hf.of_le one_le_two
  unfold InnerProfile Z axialCoeff partialX partialEta CoordinateAlgebra.L CoordinateAlgebra.d at *
  fun_prop (disch := assumption)
variable (hh : 0 < h) (hh1 : h < 1 / 2)
include hh hh1
section
variable {p : PhysicalPoint} (hp : p.1 < 1)
include hp
theorem z_eq : p.2.2 = eta h p * q h p ^ D h :=
  D_eq h ▸ (div_mul_cancel₀ _ (rpow_pos_of_pos (q_pos hh hh1 hp) _).ne').symm
theorem q_hasDerivAt_t : HasDerivAt (fun t ↦ q h (t, p.2)) (-1 / L h (eta h p)) p.1 :=
  (coordinateQ_hasDerivAt (by linarith) (by linarith) (by simpa) (((hasDerivAt_id' _).const_sub 1).prodMk $ hasDerivAt_const _ p.2.2) rfl).congr_deriv $ by
    aesop
theorem X_hasDerivAt_time :
    HasDerivAt (fun t ↦ X h (t, p.2)) (xTime (q h p) h (eta h p) $ X h p) p.1 :=
  ((hasDerivAt_const _ p.2.1).div
 (q_hasDerivAt_t hh hh1 hp) (q_pos hh hh1 hp).ne').congr_deriv $ by grind [xTime, X]

theorem q_hasDerivAt_z :
    HasDerivAt (fun z ↦ q h (p.1, (p.2.1, z)))
      (qAxial (q h p) h $ eta h p) p.2.2 := by
  apply (coordinateQ_hasDerivAt (by linarith) (by linarith) (sub_pos.2 hp) ((hasDerivAt_const _ _).prodMk $ hasDerivAt_id' _) rfl).congr_deriv
  rw [← q, ← eta, ← CoordinateAlgebra.L, qAxial, z_eq hh hh1 hp]
  have : q h p ^ D h * q h p ^ D h * q h p ^ (2 * h) = q h p := by
    simp [← rpow_add $ q_pos hh hh1 hp, CoordinateAlgebra.D]
    ring_nf
    simp
  grind

theorem eta_hasDerivAt_z :
    HasDerivAt (fun z ↦ eta h (p.1, (p.2.1, z)))
      (etaAxial (q h p) h $ eta h p) p.2.2 := by
  have hq := q_pos hh hh1 hp
  apply ((hasDerivAt_id' _).div ((q_hasDerivAt_z hh hh1 hp).rpow_const $ .inl hq.ne') $ by positivity).congr_deriv
  unfold etaAxial qAxial CoordinateAlgebra.d
  simp
  rw [z_eq hh hh1 hp, rpow_sub_one hq.ne']
  have := L_pos hh hh1 hp
  field_simp
  unfold CoordinateAlgebra.L D CoordinateAlgebra.D

  ring
section
variable (hf : DfAt f (inner h p))
include hf
theorem hasDerivAt_pullback_z :
    HasDerivAt (fun z ↦ pullback h b f (p.1, (p.2.1, z)))
      (pullback h (b - D h) (Z h b f) p) p.2.2 := by
  have hq := q_pos hh hh1 hp
  apply (((q_hasDerivAt_z hh hh1 hp).rpow_const $ .inl hq.ne').mul $ hf.hasFDerivAt.comp_hasDerivAt p.2.2 $ ((hasDerivAt_const _ _).div (q_hasDerivAt_z hh hh1 hp) hq.ne').prodMk $ eta_hasDerivAt_z hh hh1 hp).congr_deriv
  unfold pullback Z axialCoeff inner qAxial etaAxial X
  simp_all [fderiv_inner_apply, rpow_sub]
  grind

theorem partialT_pullback :
    partialT (pullback h b f) p = pullback h (b - 1) (T h b f) p := by
  have hq := q_pos hh hh1 hp
  apply (partialT_hasDerivAt _ _ $ pullback_differentiableAt hh hh1 hp hf).unique
  apply (((q_hasDerivAt_t hh hh1 hp).rpow_const $ .inl hq.ne').mul $ hf.hasFDerivAt.comp_hasDerivAt p.1 $ (X_hasDerivAt_time hh hh1 hp).prodMk $ (hasDerivAt_const _ _).div ((q_hasDerivAt_t hh hh1 hp).rpow_const $ .inl hq.ne') $ by positivity).congr_deriv
  unfold pullback T timeCoeff inner xTime
  simp [fderiv_inner_apply, rpow_sub_one hq.ne', z_eq hh hh1 hp, D_eq]
  field_simp
  ring

theorem partialS_pullback :
    partialS (pullback h b f) p = pullback h (b - 1) (partialX f) p :=
  let e1 := p.2.1
  ((pullback_differentiableAt hh hh1 hp hf).hasFDerivAt.comp_hasDerivAt e1 $ (hasDerivAt_const e1 _).prodMk $ (hasDerivAt_id e1).prodMk $ hasDerivAt_const e1 _).unique $ ((hf.hasFDerivAt.comp_hasDerivAt e1 $ ((hasDerivAt_id e1).div_const _).prodMk $ hasDerivAt_const e1 $ eta h p).const_mul $ q h p ^ b).congr_deriv $ by
          rw [fderiv_inner_apply, pullback, rpow_sub_one (q_pos hh hh1 hp).ne']
          ring
theorem partialZ_pullback :
    partialZ (pullback h b f) p = pullback h (b - D h) (Z h b f) p :=
  ((pullback_differentiableAt hh hh1 hp hf).hasFDerivAt.comp_hasDerivAt _ $ (hasDerivAt_const _ _).prodMk $ (hasDerivAt_const _ _).prodMk $ hasDerivAt_id _).unique $ by exact hasDerivAt_pullback_z hh hh1 hp hf
end
variable (hf : ContDiffAt ℝ 2 f $ inner h p)
include hf
theorem eventually_C2_inner :
    ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 f $ inner h p' :=
  (inner_smoothAt hh hh1 hp).continuousAt.eventually $ hf.eventually nofun
theorem partialS_partialS_pullback :
    partialS (partialS $ pullback h b f) p =
      pullback h (b - 2) (partialX $ partialX f) p := by
  rw [partialS, rDeriv, EventuallyEq.fderiv_eq $ ((eventually_C2_inner hh hh1 hp hf).and $ continuousAt_fst.eventually $ Iio_mem_nhds hp).mono fun y h ↦ partialS_pullback hh hh1 h.2 $ h.1.differentiableAt two_ne_zero]
  apply (partialS_pullback hh hh1 hp ((partialX_smoothAt hf le_rfl).differentiableAt one_ne_zero)).trans
  ring_nf
end
theorem isOpen_physicalDomain
    {U} (hU : IsOpen U) : IsOpen $ {p | p.1 < 1 ∧ inner h p ∈ U} :=
  ContinuousOn.isOpen_inter_preimage (fun p hp ↦ (inner_smoothAt hh hh1 hp).continuousAt.continuousWithinAt) (isOpen_lt continuous_fst continuous_const) hU
end SimilarityProfile
-- === NavierStokes.AxisSourceRegularity ===
namespace AxisSourceRegularity
open SimilarityProfile Finset
open SlowExpansionResidual (previous)
open CoordinateAlgebra (timeCoeff axialCoeff)
def axisFactor (v : InnerProfile) (w : InnerPoint) := w.1 * v w
section
variable {v : InnerProfile} {w : InnerPoint} (hv : DifferentiableAt ℝ v w)
include hv
theorem partialX_axisFactor :
    partialX (axisFactor v) w = v w + w.1 * partialX v w := by
  unfold axisFactor
  simp_all [partialX, fderiv_fun_mul, fderiv_fst]
  ring
theorem partialEta_axisFactor :
    partialEta (axisFactor v) w = w.1 * partialEta v w := by
  unfold axisFactor
  simp_all [partialEta, fderiv_fun_mul, fderiv_fst]
end
variable (h b : ℝ) {v : InnerProfile}
theorem Z_axisFactor (hv : DifferentiableAt ℝ v w) :
    Z h b (axisFactor v) w = w.1 * Z h (b - 1) v w := by
  unfold Z axialCoeff
  simp_all [partialX_axisFactor, partialEta_axisFactor, axisFactor]
  ring
theorem Z_congr_germ {f g w}
    (hfg : GermEq w f g) : Z h b f w = Z h b g w := by
  unfold Z partialX partialEta
  simp [hfg.eq_of_nhds, hfg.fderiv_eq]
variable {w : InnerPoint} (h b : ℝ)
def Z2 v :=
  Z h (b - D h) $ Z h b v
theorem Z2_axisFactor {v} (hv : ContDiffAt ℝ 2 v w) (hL : L h w.2 ≠ 0) :
    Z2 h b (axisFactor v) w = w.1 * Z2 h (b - 1) v w := by
  unfold Z2
  rw [Z_congr_germ h _ (g := axisFactor _) $ (ev2 hv).mono fun y hy ↦ Z_axisFactor h b hy,
    Z_axisFactor h _ $ (Z_smoothAt hv hL).differentiableAt one_ne_zero, sub_right_comm]
variable (U V v : ℕ → InnerProfile) (k : ℕ) (w : InnerPoint)
def slowOrder := 2 * k * h
/-- The radial source formula can be evaluated on a profile algebra or at a point. -/
@[simp] def radialSourceWith {P A : Type*} [Ring A]
    (X two four : A) (half : A → A) (eval : P → A) (dx : P → P)
    (time axial : ℝ → P → A) (shift : ℕ → A) (u v : ℕ → P) :=
  time (slowOrder h k - 1) (v k) +
    (∑ ij ∈ antidiagonal k,
      (eval (v ij.1) * (half (eval (v ij.2)) + X * eval (dx (v ij.2))) +
        eval (u ij.1) * axial (slowOrder h ij.2 - 1) (v ij.2))) -
    (four * eval (dx (v k)) + two * X * eval (dx (dx (v k)))) - shift k
def shiftedAxial :=
  previous fun k ↦ Z2 h (slowOrder h k) (V k)
def shiftedAxialFactor :=
  previous fun k ↦ Z2 h (slowOrder h k - 1) (v k)
def omega :=
  T h (slowOrder h k) (V k) w +
    (∑ ij ∈ antidiagonal k,
      (V ij.1 w * (partialX (V ij.2) w - V ij.2 w / (2 * w.1)) +
        U ij.1 w * Z h (slowOrder h ij.2) (V ij.2) w)) -
    2 * w.1 * partialX (partialX $ V k) w - shiftedAxial h V k w
def omegaDivX :=
  radialSourceWith h k w.1 2 4 (· / 2) (· w) partialX
    (fun b f ↦ T h b f w) (fun b f ↦ Z h b f w) (shiftedAxialFactor h v · w) U v
theorem omega_axisFactor (hv : ∀ j, j ≤ k → ContDiffAt ℝ 2 (v j) w) (hL : L h w.2 ≠ 0) :
    omega h U (axisFactor $ v ·) k w = w.1 * omegaDivX h U v k w := by
  have hk := hv k le_rfl
  have e := hk.differentiableAt two_ne_zero
  unfold omega omegaDivX radialSourceWith T timeCoeff
  rw [partialX_axisFactor e, partialEta_axisFactor e, (show shiftedAxial h _ k w = w.1 * shiftedAxialFactor h v k w by
        cases k
        unfold shiftedAxial shiftedAxialFactor
        simp
        exact Z2_axisFactor h _ (hv _ $ by omega) hL), mul_sub, mul_sub, mul_add _ $ _ / _, mul_sum]
  congr 2
  congr 1
  unfold axisFactor
  ring
  apply sum_congr rfl
  intro ij hij
  have := (hv ij.2 $ by aesop).differentiableAt two_ne_zero
  simp_all [partialX_axisFactor, Z_axisFactor, axisFactor]
  grind
  rw [partialX, rDeriv, EventuallyEq.fderiv_eq $ (ev2 hk).mono fun _ ↦ partialX_axisFactor, (e.hasFDerivAt.fun_add $ hasFDerivAt_fst.fun_mul ((partialX_smoothAt hk le_rfl).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
  unfold partialX
  simp
  ring
section
variable {v : InnerProfile} {w : InnerPoint} (hv : SmAt v w) (hL : L h w.2 ≠ 0)
include hv hL
theorem Z_smooth : SmAt (Z h b v) w := by
  unfold InnerProfile SmAt Z axialCoeff partialX partialEta CoordinateAlgebra.L CoordinateAlgebra.d at *
  fun_prop (disch := assumption)
theorem Z2_smooth : SmAt (Z2 h b v) w :=
  Z_smooth h _ (Z_smooth h b hv hL) hL
end
theorem omegaDivX_smooth
    (hU : ∀ j, SmAt (U j) w)
    (hv : ∀ j, SmAt (v j) w) (hL : L h w.2 ≠ 0) :
    SmAt (omegaDivX h U v k) w := by
  unfold InnerProfile omegaDivX T Z timeCoeff axialCoeff partialX partialEta CoordinateAlgebra.L CoordinateAlgebra.d at *
  apply ContDiffAt.sub (by fun_prop (disch := assumption))
  cases k
  exact contDiffAt_const
  exact Z2_smooth h _ (hv _) hL
def previousOmegaDivX := previous (omegaDivX h U v)
end AxisSourceRegularity
end NavierStokes
end
