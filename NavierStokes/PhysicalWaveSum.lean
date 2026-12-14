import NavierStokes.PhaseJetBounds
import PDE.FourierElliptic.PolarCharts
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational

/-!
# Physical wave sums

Affine slot charts over the fixed torus cover, partitioned wave covariance with dyadic labels,
physical graph bounds with radial exponents, and label regions of the dyadic and slow masks.
-/

open scoped BigOperators ContDiff Topology InnerProductSpace
noncomputable section
namespace NavierStokes
open Function MeasureTheory AddCircle AxisymmetricFields CoordinateAlgebra Filter Set
-- === NavierStokes.TorusAverages ===
section
open scoped Interval TorusAverages
namespace TorusAverages
open TorusInverse SmoothFourierData Real
open Int (le_ceil)
open LinearMap (det)
open Measure (IsAddHaarMeasure map_linearMap_addHaar_eq_smul_addHaar)
open Module.Basis (finTwoProd)
open Prod (fst_add smul_fst smul_snd snd_add)
open SmoothLoop (angularMean)
variable (z : Plane)
attribute [local instance] NavierStokes.TorusAverages.instIsAddHaarMeasureTorusTorusMeasure
def coverEquiv : EquivR Plane Plane :=
  slotChart (vr := (3, 1)) (vt := (1, 5)) $ by norm_num
open SlotGeometry in
theorem coverEquiv_apply Y : coverEquiv Y = cover Y := by
  simp [coverEquiv, slotChart_apply, mul_comm]
abbrev covering : Plane → Plane := SlotGeometry.cover
def torusCovering : Torus →+ Torus where
  toFun z := ![3 • z 0 + z 1, z 0 + 5 • z 1]
  map_zero' := by simp
  map_add' z w := by ext i
                     fin_cases i <;> simp <;> abel
theorem quotient_covering :
    quotientPoint (covering z) = torusCovering (quotientPoint z) := by
  bound
variable {V : Type*} (k : Frequency)
theorem squareAverage_covering_iterate {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Plane → V} (hf : Continuous f) (hp : UnitPeriodic f) n :
    squareAverage (f $ covering^[n] ·) = squareAverage f := by
  let g := descendContinuous f hp hf
  rw [← torusLift_descendContinuous f hp hf, squareAverage_torusLift]
  change (∫ z in fundamentalSquare, g (quotientPoint (covering^[n] z))) = _
  convert integral_torus_comp
    (((torusCovering.measurePreserving (show Continuous torusCovering by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      exact ((continuous_apply 0).nsmul 3).add (continuous_apply 1)
      continuity) (fun z ↦ by
    obtain ⟨w, rfl⟩ := quotientPoint_openQuotient.surjective z
    exact ⟨quotientPoint (coverEquiv.symm w), by
      rw [← quotient_covering, covering, ← coverEquiv_apply, coverEquiv.apply_symm_apply]⟩) rfl).iterate n).comp
      quotientPoint_measurePreserving) g using 1
  congr 1 with z
  rw [Semiconj.iterate_right quotient_covering n]
  rfl
variable {s} (ci r0 : ℝ)
theorem squareAverage_periodize_covering_real {f : Plane → ℝ}
    (hf : Continuous f) (hcf : HasCompactSupport f) n :
    squareAverage (periodize f $ covering^[n] ·) = ∫ z, f z := by
  rw [squareAverage_covering_iterate (periodize_continuous hf hcf)
    (fun z k ↦ by
      simpa [periodize, add_assoc, add_comm z] using
        (Equiv.addRight k).tsum_eq (f $ latticePoint · + z)) n]
  have hi : Integrable f := hf.integrable_of_hasCompactSupport hcf
  unfold squareAverage periodize
  rw [integral_tsum (μ := volume.restrict fundamentalSquare)
    (f := fun (k : Frequency) z ↦ f (latticePoint k + z))
    (fun k ↦ (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable)]
  exact (fundamentalSquare_isAddFundamentalDomain.integral_eq_tsum'' f hi).symm
  change (∑' k : Frequency, ∫⁻ z in fundamentalSquare, ‖f (k +ᵥ z)‖ₑ) ≠ ⊤
  rw [← fundamentalSquare_isAddFundamentalDomain.lintegral_eq_tsum'' (‖f ·‖ₑ)]
  exact hi.hasFiniteIntegral.ne
variable {t}
theorem productProfile_hasCompactSupport {a b : Rfn}
    (ha : HasCompactSupport a) (hb : HasCompactSupport b) :
    HasCompactSupport (fun z : Plane ↦ a z.1 * b z.2) := .of_support_subset_isCompact (ha.isCompact.prod hb.isCompact) fun z hz ↦
    (mul_ne_zero_iff.mp hz).imp (fun h ↦ subset_tsupport a h) (fun h ↦ subset_tsupport b h)
end TorusAverages
end
-- === NavierStokes.SquaredPartition ===
namespace SquaredPartition
open ChartScales Real SlotColoring
open Finset (mem_univ prod_congr prod_ne_zero_iff)
open Int (cast_add floor_le lt_floor_add_one toNat_of_nonneg)
variable {q x : ℝ}
section
variable {ι κ X} (hq : 0 < q) (n : ℕ)
theorem integerQ_nat : integerQ (n : ℤ) = Q n := rfl
def nativeSpacing := (S n ^ 3)⁻¹
theorem nativeSpacing_pos {n} (hn : 1 ≤ n) : 0 < nativeSpacing n :=
  inv_pos.mpr $ pow_pos (S_pos hn) _
section
variable (k : Grid)
abbrev nativeMask x :=
  productMask (nativeSpacing n) k (gridReadout x)

def gridBox (k : Grid) (a : ℝ) : Set SlowPoint :=
  {x | ∀ j, |slowCoord x j - nativeSpacing n * (k j : ℝ)| ≤ a * nativeSpacing n}

end
theorem nativeMask_tsupport_subset {n} (hn : 1 ≤ n) k :
    tsupport (nativeMask n k) ⊆ gridBox n k 1 := fun x hx j ↦ by
  have h := productMask_tsupport_subset _ (nativeSpacing_pos hn) k
    (tsupport_comp_subset_preimage _ gridReadout.continuous hx) j (mem_univ j)
  simp at h ⊢
  grind

section
variable (D : ℝ) (n : ℕ)
def physicalSlowMask (k : Grid) (x : SlowPoint) :=
  nativeMask n k (unscaleSlow D (Q n) x)

theorem width_eq_scale j :
    width D j n = Q n ^ axisExponent D j * nativeSpacing n := by
  unfold width
  rw [spacing_eq_scaled_mesh]
  aesop

variable {n} in
theorem physicalSlowMask_tsupport_subset_physicalBox (hn : 1 ≤ n) k sign :
    tsupport (physicalSlowMask D n k) ⊆ physicalBox D (n, k, sign) := by
  intro x hx j
  have hb := nativeMask_tsupport_subset hn k
    (tsupport_comp_subset_preimage (nativeMask n k) (f := unscaleSlow D (Q n))
      (by fun_prop) hx) j
  have hp := rpow_pos_of_pos (Q_pos n) (axisExponent D j)
  rw [slowCoord_unscale, one_mul, div_sub' hp.ne', abs_div, abs_of_pos hp] at hb
  rw [width_eq_scale, mul_assoc]
  linarith [(div_le_iff₀ hp).mp hb, mul_pos hp (nativeSpacing_pos hn)]
end
end
end SquaredPartition
-- === NavierStokes.CommonCoverSolve ===
namespace CommonCoverSolve
open TorusInverse TorusAverages ContinuousLinearMap
open Finset (mem_range range single_le_sum)
open ContinuousLinearEquiv (apply_symm_apply symm_apply_apply)
open SlotGeometry
variable (d D : ℕ)
/-- The chart uses the same cover as the periodic averaging map. -/
def coverPower (d : ℕ) : EquivR Plane Plane :=
  (coverEquiv.toLinearEquiv ^ d).toContinuousLinearEquiv

theorem coverPower_iterate Y : coverPower d Y = covering^[d] Y := by
  change (coverEquiv.toLinearEquiv ^ d) Y = _
  rw [LinearEquiv.pow_apply, show (coverEquiv.toLinearEquiv : Plane → Plane) = covering from funext coverEquiv_apply]

theorem coverPower_apply Y : coverPower d Y = (cover ^ d) Y :=
  (coverPower_iterate d Y).trans (congrFun (FunLike.coe_pow_eq_iterate cover d) Y).symm
def coverIndex (k : Frequency) := indexMap^[d] k
structure Geometry where
  gap : ℕ
  basis : EquivR Plane Plane
  center : Plane
namespace Geometry
variable (g : Geometry) (k : Frequency)
def coordinates Y :=
  g.basis.symm $ coverPower g.gap Y - g.center - latticePoint k
section
variable (z : Plane)
def point :=
  (coverPower g.gap).symm $ g.center + latticePoint k + g.basis z
theorem coordinates_point :
    g.coordinates k (g.point k z) = z := by
  grind [coordinates, point, apply_symm_apply, symm_apply_apply]
end
theorem point_coordinates Y :
    g.point k (g.coordinates k Y) = Y := by
  simp [point, coordinates]
theorem point_add z h :
    g.point k (z + h) = g.point k z + (coverPower g.gap).symm (g.basis h) := by
  grind [point]
section
variable (Y : Plane)
def path eta :=
  g.point k ((g.coordinates k Y).1, eta)
section
variable (eta : ℝ)
theorem coordinates_path :
    g.coordinates k (g.path k Y eta) = ((g.coordinates k Y).1, eta) :=
  g.coordinates_point k _
theorem path_current :
    g.path k Y (g.coordinates k Y).2 = Y := g.point_coordinates k Y
end
end
section
variable (n : Frequency)
theorem point_deck z :
    g.point (k + coverIndex g.gap n) z = g.point k z + latticePoint n := by
  unfold point
  rw [show g.center + latticePoint (k + coverIndex g.gap n) + g.basis z = (g.center + latticePoint k + g.basis z) + coverPower g.gap (latticePoint n) by
      rw [map_add, coverPower_apply, cover_pow_lattice, coverIndex]
      abel, map_add, symm_apply_apply]
theorem coordinates_deck (Y : Plane) :
    g.coordinates (k + coverIndex g.gap n) (Y + latticePoint n) =
      g.coordinates k Y := by
  rw [← g.point_coordinates k Y, ← g.point_deck, g.coordinates_point, g.coordinates_point]
end
theorem coordinates_contDiff : Sm $ g.coordinates k :=
  g.basis.symm.contDiff.comp
    $ ((coverPower g.gap).contDiff.sub contDiff_const).sub contDiff_const
end Geometry
def PeriodicAt {P V : Type} (f : P × Plane → V) p :=
  ∀ Y, ∀ n,
    f (p, Y + latticePoint n) = f (p, Y)
section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
namespace Geometry
theorem finite_copy_cutoffs (g : Geometry) {κ : Plane → ℝ}
    (hkq : HasCompactSupport κ) (R : ℝ) :
    ∃ s : Finset Frequency, ∀ Y, ‖Y‖ ≤ R →
      ∀ k : Frequency, k ∉ s → κ (g.coordinates k Y) = 0 := by
  classical
  let L := (coverPower g.gap : LinR Plane Plane)
  obtain ⟨s, hs⟩ := finite_translates_on_ball
    (nativeField_hasCompactSupport g.basis g.center hkq) (‖L‖ * R)
  refine ⟨s.image Neg.neg, fun Y hY k hk ↦ ?_⟩
  exact congrArg κ (by
    change g.basis.symm (L Y - g.center - latticePoint k) =
      g.basis.symm (latticePoint (-k) + L Y - g.center)
    rw [map_neg]
    abel) |>.trans $ hs _ ((L.le_opNorm Y).trans $ by gcongr) (-k) $ by aesop
end Geometry
end
def coveringBound :=
  1 + ∑ d ∈ range (D + 1),
    (‖(coverPower d : LinR Plane Plane)‖ + ‖((coverPower d).symm : LinR Plane Plane)‖)
theorem coveringBound_pos : 0 < coveringBound D := by
  unfold coveringBound
  positivity
section
variable {d D} (hd : d ≤ D)
include hd
theorem coveringPair_le_bound :
    ‖(coverPower d : LinR Plane Plane)‖ + ‖((coverPower d).symm : LinR Plane Plane)‖ ≤ coveringBound D :=
  (single_le_sum (f := fun i ↦ ‖(coverPower i : LinR Plane Plane)‖ + ‖((coverPower i).symm : LinR Plane Plane)‖)
    (fun i _ ↦ by positivity) (mem_range.mpr $ Nat.lt_succ_of_le hd)).trans
      (le_add_of_nonneg_left zero_le_one)
theorem coveringNorm_le_bound :
    ‖(coverPower d : LinR Plane Plane)‖ ≤ coveringBound D :=
  (le_add_of_nonneg_right $ norm_nonneg _).trans (coveringPair_le_bound hd)
theorem inverseCoveringNorm_le_bound :
    ‖((coverPower d).symm : LinR Plane Plane)‖ ≤ coveringBound D :=
  (le_add_of_nonneg_left $ norm_nonneg _).trans (coveringPair_le_bound hd)
end
namespace Geometry
variable (g : Geometry)
def coordinateLinear : LinR Plane Plane :=
  (g.basis.symm : LinR Plane Plane).comp (coverPower g.gap : LinR Plane Plane)
def pointLinear : LinR Plane Plane :=
  ((coverPower g.gap).symm : LinR Plane Plane).comp (g.basis : LinR Plane Plane)
theorem coordinates_eq_affine k Y :
    g.coordinates k Y = g.coordinates k 0 + g.coordinateLinear Y := by
  simp only [coordinates, coordinateLinear]
  simp
  abel

end Geometry
end CommonCoverSolve
-- === NavierStokes.PartitionedCovariance ===
namespace PartitionedCovariance
open Prod Matrix Real SlotColoring SlotGeometry SmoothCovariance SmoothLoop SquaredPartition TorusAverages Finset
def cutoff (r : ℝ) : Rfn := gridMask r 0
theorem cutoff_continuous {r} : Continuous $ cutoff r :=
  (gridMask_smooth r 0).continuous
section
variable {r : ℝ} (hr : 0 < r)
include hr
theorem cutoff_compact : HasCompactSupport $ cutoff r :=
  gridMask_compactSupport r hr 0
theorem cutoff_support : support (cutoff r) = Ioo (-r) r := by
  simpa [cutoff] using gridMask_support r hr 0
end
def nativePrefactor (vr vt : Plane) (r : ℝ) :=
  (|vr.1 * vt.2 - vr.2 * vt.1| / 2) * ∫ ξ, cutoff r ξ ^ 2
structure Pulse where
  ψ : Rfn
  x : Rfn
  t : ℝ → Vec2
  ψ_continuous : Continuous ψ
  x_continuous : Continuous x
  t_continuous : Continuous t
  ψ_compact : HasCompactSupport ψ
section
variable (P : Pulse)
def Pulse.column (ci : ℝ) : Vec2 :=
  PulseCovariance.actualColumn ci P.ψ P.x P.t
section
variable (r : ℝ)
def Pulse.component (i : Fin 3) : Rfn := Fin.cases P.x (fun j v ↦ P.t v j) i
def Pulse.profile (i : Fin 3) (z : Plane) :=
  cutoff r z.1 * P.ψ z.2 * P.component i z.2
end
end
section
variable {vr vt : Plane} (center : Plane)
def nativePulse (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
    (ci r : ℝ) (f : Plane → ℝ) : Plane → ℝ :=
  nativeField (slotChart hdet) center
    $ transverseStretch ci r f

section
variable (amplitude : ℝ) (n : ℕ) (f : Plane → ℝ) (mode : ℤ) (phase : Plane → ℝ) (Y : Plane)
def covered :=
  periodize f $ covering^[n] Y
def wave
    (θ : ℝ) :=
  amplitude * covered n f Y * cos ((mode : ℝ) * θ + phase Y)
end
def doubleAverage (f : Plane → Rfn) :=
  squareAverage (angularMean $ f ·)
theorem doubleAverage_const_mul a f :
    doubleAverage (fun Y θ ↦ a * f Y θ) = a * doubleAverage f := by
  simp [doubleAverage, angularMean_const_mul, squareAverage, integral_const_mul]
end
theorem angularMean_wave_product a n f g mode
    (hmode : mode ≠ 0) phase Y :
    angularMean (fun θ ↦ wave a n f mode phase Y θ * wave a n g mode phase Y θ) =
      (a ^ 2 * covered n f Y * covered n g Y) * (1 / 2) := by
  have angularMean_cos_sq_harmonic phase : angularMean (fun θ ↦ cos ((mode : ℝ) * θ + phase) ^ 2) = 1 / 2 := by
    unfold angularMean
    rw [intervalIntegral.integral_comp_mul_add (cos · ^ 2) (by simp_all) phase,
      integral_cos_sq]
    simp only [add_comm _ phase, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi, smul_eq_mul]
    field_simp
    ring
  rw [← angularMean_cos_sq_harmonic (phase Y), ← angularMean_const_mul]
  congr 1
  funext θ
  unfold wave
  ring
open Pulse in
theorem Pulse.wave_covariance (P : Pulse) {vr vt : Plane} (center : Plane)
    (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0) (ci r : ℝ) (hci : 0 < ci) (hr : 0 < r)
    (S : Set Plane) (hS : InjOn quotientPoint S)
    (hprofile : ∀ i, support (nativePulse center hdet ci r (P.profile r i)) ⊆ S)
    (a : ℝ) (n : ℕ) (phase : Plane → ℝ) (mode : ℤ) (hmode : mode ≠ 0) (i : Fin 2) :
    doubleAverage (fun Y θ ↦
      wave a n (nativePulse center hdet ci r (P.profile r 0)) mode phase Y θ *
      wave a n (nativePulse center hdet ci r (P.profile r i.succ)) mode phase Y θ) =
      a ^ 2 * nativePrefactor vr vt r * P.column ci i := by
  let f := nativePulse center hdet ci r (P.profile r 0)
  let g := nativePulse center hdet ci r (P.profile r i.succ)
  let A ξ := cutoff r ξ ^ 2
  let B v := P.ψ v ^ 2 * P.x v * P.t v i
  let e := nativePulse center hdet ci r fun z ↦ A z.1 * B z.2
  have hB :=
    ((P.ψ_continuous.pow 2).mul P.x_continuous).mul $ (continuous_apply i).comp P.t_continuous
  have hcA := (cutoff_compact hr).comp_left (zero_pow two_ne_zero)
  change doubleAverage (fun Y θ ↦ wave a n f mode phase Y θ * wave a n g mode phase Y θ) = _
  have havg Y : covered n f Y * covered n g Y = covered n e Y :=
    (periodize_mul_of_injective_support hS (hprofile 0) (hprofile i.succ) _).trans $
      congrArg (covered n · Y) (by
    funext y
    simp [e, A, B, nativePulse, nativeField, transverseStretch, profile, component]
    ring)
  simp_rw [doubleAverage, angularMean_wave_product _ _ _ _ mode hmode phase,
    mul_assoc (a ^ 2), havg, ← mul_assoc, mul_right_comm _ (covered n e _), squareAverage,
    integral_const_mul]
  rw [← squareAverage]
  unfold covered e nativePulse
  rw [transverseStretch_eq_nativeField r hci.ne',
    squareAverage_periodize_covering_real
      (nativeField_continuous _ _ $ nativeField_continuous _ _
        (show Continuous (fun z : Plane ↦ A z.1 * B z.2) from
          ((cutoff_continuous.pow 2).comp continuous_fst).mul (hB.comp continuous_snd)))
      (nativeField_hasCompactSupport _ _ $ nativeField_hasCompactSupport _ _ $
        productProfile_hasCompactSupport hcA ((P.ψ_compact.comp_left (zero_pow two_ne_zero)).mul_right.mul_right)),
    integral_nativeField, det_slotChart, integral_nativeField, transverseChart, det_slotChart]
  rw [Measure.volume_eq_prod, integral_prod_mul]
  simp [nativePrefactor, Pulse.column, PulseCovariance.actualColumn, abs_of_pos hci, A]
  ring
theorem covered_support {S} (hf : support f ⊆ S) n :
    support (covered n f) ⊆ liftedSupport n S := by
  intro Y hY
  obtain ⟨k, hk⟩ : ∃ k, f (latticePoint k + covering^[n] Y) ≠ 0 := by
    by_contra! hz
    exact hY (by simp [covered, periodize, hz])
  exact ⟨_, hf hk, SlotGeometry.torusEq_iff_exists_latticePoint.mpr
    ⟨-k, by simp⟩⟩
def slotCenter (h : ℝ) (L : Label) : Plane :=
  center (Fintype.card Palette) (nativeGap h)
    $ color L
def slotSet (h r : ℝ) (vr vt : Plane) (L : Label) : Set Plane :=
  orientedRectangle (slotCenter h L) vr vt $ 2 * r
structure SlotSystem (D h : ℝ) (vr vt : Plane) where
  radius : ℝ
  radius_pos : 0 < radius
  injective : ∀ L, InjOn quotientPoint $ slotSet h radius vr vt L
  disjoint : ∀ L M, Adj D L M →
    Disjoint
      (liftedSupport (nativeIndex h L.1) $ slotSet h radius vr vt L)
      (liftedSupport (nativeIndex h M.1) $ slotSet h radius vr vt M)
def physicalMask (D : ℝ) (L : Label) (q : ℝ) (x : SlowPoint) :=
  dyadicMask (L.1 : ℤ) q * physicalSlowMask D L.1 L.2.1 x
def pairMatrix (vr vt : Plane) (r : ℝ) (ci : Vec2) (P : Fin 2 → Pulse) : Mat2 :=
  fun i j ↦ nativePrefactor vr vt r * (P j).column (ci j) i
section
variable (ε mask)
def amplitude (H : Mat2) (T : Vec2) (j : Fin 2) :=
  sqrt ε * amplitudes H T j * mask
theorem weighted_columns_reconstruct (he : 0 ≤ ε) {H T} (hcone : StrictCone H T)
    i : (∑ j, amplitude ε mask H T j ^ 2 * H i j) = ε * mask ^ 2 * T i := by
  have hrec := congrFun ((show H.mulVec (amplitudes H T · ^ 2) = T by
    rw [show (amplitudes H T · ^ 2) = weights H T by
        funext i
        exact sq_sqrt $ le_of_lt $ hcone.weights_pos i]
    exact by
      rw [← inverse_formula, mulVec_mulVec, mul_nonsing_inv _ hcone.det_ne_zero.isUnit, one_mulVec])) i
  simp [mulVec] at hrec
  simp [amplitude]
  grind
end
section
variable {ι : Type*} (s)
theorem doubleAverage_sum (f : ι → Plane → Rfn)
    (hth : ∀ a ∈ s, ∀ Y, Continuous $ f a Y)
    (hY : ∀ a ∈ s, Continuous (angularMean $ f a ·)) :
    doubleAverage (fun Y θ ↦ ∑ a ∈ s, f a Y θ) = ∑ a ∈ s, doubleAverage (f a) := by
  unfold doubleAverage
  simp_rw [angularMean_sum s _ fun a ha ↦ hth a ha _]
  exact integral_finsetSum s fun a ha ↦ squareIntegrable (hY a ha)

theorem sum_product_diagonal (f g : ι → ℝ)
    (hcross : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → f a * g b = 0) :
    (∑ a ∈ s, f a) * (∑ a ∈ s, g a) = ∑ a ∈ s, f a * g a := by
  classical
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [mul_sum, sum_eq_single a]
  · grind
  simp_all
end
section
variable (P : Pulse)
theorem Pulse.profile_continuous (r : ℝ) i : Continuous $ P.profile r i :=
  (cutoff_continuous.comp continuous_fst).mul (P.ψ_continuous.comp continuous_snd)
    |>.mul ((Fin.cases (motive := fun i ↦ Continuous (P.component i)) P.x_continuous
      (fun j ↦ (continuous_apply j).comp P.t_continuous) i).comp continuous_snd)
end
variable {f : Plane → ℝ}
theorem SlotSystem.wave_cross_zero {D h : ℝ} {vr vt : Plane} (sys : SlotSystem D h vr vt)
    {L M : Label} (hL : 1 ≤ L.1) (hM : 1 ≤ M.1) (hne : L ≠ M)
    {f g : Plane → ℝ} (hf : support f ⊆ slotSet h sys.radius vr vt L)
    (hg : support g ⊆ slotSet h sys.radius vr vt M) {q} (hq : 0 < q)
    x Y θ a b modeL modeM
    (phaseL phaseM : Plane → ℝ) :
    wave (a * physicalMask D L q x) (nativeIndex h L.1) f modeL phaseL Y θ *
      wave (b * physicalMask D M q x) (nativeIndex h M.1) g modeM phaseM Y θ = 0 := by
  by_contra hc
  simp [wave, physicalMask, dyadicMask_eq_line _ hq] at hc
  obtain ⟨⟨⟨⟨-, hdL, hsL⟩, hfY⟩, -⟩, ⟨⟨-, hdM, hsM⟩, hgY⟩, -⟩ := hc
  have hl := (Set.ext_iff.1 (lineMask_support _) _).1 hdL
  have hm := (Set.ext_iff.1 (lineMask_support _) _).1 hdM
  simp at hl hm
  exact Set.disjoint_left.mp (sys.disjoint L M ⟨hL, hM, hne, by exact_mod_cast (by linarith : (L.1 : ℝ) ≤ M.1 + 4), by exact_mod_cast (by linarith : (M.1 : ℝ) ≤ L.1 + 4), x, physicalSlowMask_tsupport_subset_physicalBox D hL L.2.1 L.2.2 $ subset_tsupport _ hsL, physicalSlowMask_tsupport_subset_physicalBox D hM M.2.1 M.2.2 $ subset_tsupport _ hsM⟩) (covered_support hf _ hfY) $ covered_support hg _ hgY
abbrev UnsignedLabel := ℕ × Grid
section
variable (U : UnsignedLabel)
def signedLabel (j : Fin 2) : Label :=
  (U.1, U.2, if j = 0 then false else true)
theorem signedLabel_injective : Injective $ signedLabel U := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [signedLabel]
end
def mask (D : ℝ) (U : UnsignedLabel) (q : ℝ) (x : SlowPoint) :=
  physicalMask D (signedLabel U 0) q x
structure PairData {D h : ℝ} {vr vt : Plane} (sys : SlotSystem D h vr vt) (U : UnsignedLabel) where
  pulses : Fin 2 → Pulse
  ci : Vec2
  ci_pos : ∀ j, 0 < ci j
  fits : ∀ j, support (pulses j).ψ ⊆ Icc 0 (2 * sys.radius / ci j)
  modes : Fin 2 → ℤ
  modes_ne : ∀ j, modes j ≠ 0
  phases : Fin 2 → Plane → ℝ
section
variable {D h : ℝ} {vr vt : Plane} {sys : SlotSystem D h vr vt} {U : UnsignedLabel} (P : PairData sys U)
def PairData.matrix := pairMatrix vr vt sys.radius P.ci P.pulses
section
variable (hdet : vr.1 * vt.2 - vr.2 * vt.1 ≠ 0)
section
variable (j)
def PairData.raw (i : Fin 3) :=
  nativePulse (slotCenter h $ signedLabel U j) hdet (P.ci j) sys.radius
    $ (P.pulses j).profile sys.radius i
theorem PairData.raw_support i :
    support (P.raw hdet j i) ⊆ slotSet h sys.radius vr vt (signedLabel U j) := by
  intro z hz
  let r := sys.radius
  let c := slotCenter h $ signedLabel U j
  let w := (slotChart hdet).symm (z - c)
  have hci := P.ci_pos j
  have h' := (mul_ne_zero_iff.mp hz).1
  have ha := (mul_ne_zero_iff.mp h').1
  change w.1 ∈ support (cutoff r) at ha
  rw [cutoff_support sys.radius_pos] at ha
  obtain ⟨hl, hu⟩ := (P.fits j (mul_ne_zero_iff.mp h').2)
  rw [le_div_iff₀ hci, zero_mul] at hl
  rw [div_le_div_iff_of_pos_right hci] at hu
  have hw := (slotChart hdet).apply_symm_apply (z - c)
  rw [slotChart_apply] at hw
  exact ⟨w.1, w.2, by grind, by grind, by grind⟩
theorem PairData.raw_compact i : HasCompactSupport $ P.raw hdet j i :=
  by
    unfold PairData.raw nativePulse
    rw [transverseStretch_eq_nativeField _ (P.ci_pos j).ne']
    refine nativeField_hasCompactSupport _ _ $ nativeField_hasCompactSupport _ _ ?_
    change HasCompactSupport (fun z : Plane ↦ cutoff sys.radius z.1 * _ * _)
    simpa only [Pi.mul_apply, mul_assoc] using productProfile_hasCompactSupport (cutoff_compact sys.radius_pos)
      ((P.pulses j).ψ_compact.mul_right (f' := (P.pulses j).component i))
end
end
end
section
variable (D : ℝ) (N : ℕ)
def tailLabel (U : UnsignedLabel) : UnsignedLabel := (U.1 + N, U.2)
theorem tailLabel_injective : Injective $ tailLabel N := (show Injective (· + N) from fun _ _ ↦ Nat.add_right_cancel).prodMap injective_id
def dyadicTail (N : ℕ) (q : ℝ) :=
  ∑ᶠ n : ℕ, dyadicMask ((n + N : ℕ) : ℤ) q ^ 2
section
variable {q : ℝ} (hq : 0 < q)
include hq
theorem mask_tail_eq_dyadicTail x :
    (∑ᶠ U : UnsignedLabel, mask D (tailLabel N U) q x ^ 2) = dyadicTail N q := by
  rw [finsum_curry _ $ (show (support (fun U : UnsignedLabel ↦ mask D (tailLabel N U) q x)).Finite by
    refine ((((dyadicMask_locallyFinite.point_finite ⟨q, hq⟩).preimage Nat.cast_injective.injOn).biUnion fun n _ ↦ ((productMask_locallyFinite (nativeSpacing n)).point_finite $ gridReadout $ unscaleSlow D (ChartScales.Q n) x).image (n, ·)).preimage (tailLabel_injective N).injOn).subset ?_
    rintro U h
    simp [mask, physicalMask] at h
    exact mem_iUnion₂.2 ⟨_, h.1, _, h.2, rfl⟩).subset (by simp), dyadicTail]
  refine finsum_congr fun n ↦ ?_
  simp [mask, physicalMask, signedLabel, tailLabel, mul_pow]
  rw [← mul_finsum _ _, show (∑ᶠ k : Grid, physicalSlowMask D (n + N) k x ^ 2) = 1 from productMask_sum_sq .., mul_one]
theorem physical_mask_tail_sum_sq
    (hqN : q ≤ ChartScales.Q N) x :
    (∑ᶠ U : UnsignedLabel, mask D (tailLabel N U) q x ^ 2) = 1 := by
  rw [mask_tail_eq_dyadicTail D N hq x, dyadicTail]
  simp_rw [Nat.cast_add, dyadicMask_add]
  exact dyadicMask_nat_sum_sq (div_pos hq $ integerQ_pos _) $ (div_le_one $ integerQ_pos _).mpr (by simpa)
end
end
end PartitionedCovariance
-- === NavierStokes.PolarCharts ===
namespace PolarCharts
open RadialPullback Real Metric Prod
variable (j : Index)
section
variable {p : Plane} (hp : 0 < p.1)
private theorem baseChart_eq_polarCoord (hp : 0 < p.1) :
    baseChart p = polarCoord p := by
  have h := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (.inl hp) :
    |(Complex.equivRealProd.symm p).arg| < π / 2)
  exact Prod.ext rfl (by simpa [baseChart] using arctan_tan h.1 h.2)
theorem polar_localChart {p} (hp : 0 < (rotate j p).1) :
    polar (localChart j p) = p := by
  rw [localChart, polar_add_offset, Prod.eta, baseChart_eq_polarCoord hp,
    show polar (polarCoord (rotate j p)) = rotate j p from polarCoord.left_inv (.inl hp)]
  simpa using rotate_unrotate (-j) p
end
variable {a : ℝ} (ha : 0 < a)
section
include ha
section
variable (j : Index)
section
variable {p : Plane} (hp : p ∈ chartDomain a j)
include hp
theorem polar_chart : polar (chart a j p) = p := by
  rw [chart_eq_localChart ha j hp]
  apply polar_localChart
  grind [chartDomain]
end
theorem chart_polar {r θ}
    (hr : 0 < r) (hth : θ - offset j ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hp : polar (r, θ) ∈ chartDomain a j) : chart a j (polar (r, θ)) = (r, θ) := by
  rw [chart_eq_localChart ha j hp, localChart,
    show polar (r, θ) = rotate (-j) (polar (r, θ - offset j)) by
      simpa using polar_add_offset j r (θ - offset j),
    rotate_unrotate, baseChart_eq_polarCoord (mul_pos hr (cos_pos_of_mem_Ioo hth))]
  have hrθ : (r, θ - offset j) ∈ polarCoord.target :=
    ⟨hr, ⟨by grind, by grind⟩⟩
  change ((polarCoord (polarCoord.symm (r, θ - offset j))).1,
    (polarCoord (polarCoord.symm (r, θ - offset j))).2 + offset j) = _
  rw [polarCoord.right_inv hrθ]
  simp
end
end
end PolarCharts
namespace CorrectionInitialization.CommonWindow
open Finset ChartScales
def levels (n : ℕ) : Finset ℕ :=
  insert n $ Icc (max 1 $ n - 2) $ n + 2
def index (h : ℝ) (n : ℕ) : ℕ :=
  ((levels n).image $ nativeIndex h).min' (by simp [levels])
theorem index_le (hm : m ∈ levels n) : index h n ≤ nativeIndex h m :=
  min'_le _ _ $ mem_image_of_mem _ hm
theorem index_le_native h n : index h n ≤ nativeIndex h n :=
  index_le $ ((mem_insert_self _ _))
end CorrectionInitialization.CommonWindow

-- === NavierStokes.PhysicalGraphBounds ===
namespace PhysicalGraphBounds
open ChartScales Finset PolarCharts Real SlotGeometry ContinuousLinearMap PiLp Metric
open Complex (I exp norm_exp_ofReal_mul_I ofRealCLM)
open CorrectionInitialization.CommonWindow (index index_le_native)
variable {E : Type*} {a b B : ℝ} {k : ℕ}
def radialDirection : Plane := TorusInverse.vector .radial
def timeDirection : Plane := TorusInverse.vector .temporal
/-- The unscaled graph, in radius, time, axial, and torus coordinates. -/
abbrev absoluteGraph (h r t z : ℝ) : MeanPoint :=
  ((r, (1 - t, z)), r ^ radialExponent h • radialDirection + t • timeDirection)
theorem cover_pow_smul {v : Plane} {a : ℝ} (he : cover v = a • v) i :
    (cover ^ i) v = a ^ i • v := by
  induction i with
  | zero => simp
  | succ i hi => rw [pow_succ', _root_.mul_apply_eq_comp, hi, map_smul, he, smul_smul, pow_succ]

theorem cover_pow_radialDirection i :
    (cover ^ i) radialDirection = Lambda ^ i • radialDirection :=
  cover_pow_smul (by
    ext <;> simp [cover_apply, radialDirection, TorusInverse.vector, Lambda] <;>
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) i

theorem cover_pow_timeDirection i :
    (cover ^ i) timeDirection = Tg ^ i • timeDirection :=
  cover_pow_smul (by
    ext <;> simp [cover_apply, timeDirection, TorusInverse.vector, Tg, SlotColoring.coverGrowth] <;>
      nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]) i
section
variable (d : ℝ)
def radialProfile (y : Plane) : Plane :=
  radius y ^ d • radialDirection
theorem sum_sq_pos {y : Plane} (hy : y ≠ 0) : 0 < y.1 ^ 2 + y.2 ^ 2 := by
  by_contra hn
  exact hy $ Prod.ext (show y.1 = 0 by nlinarith) $ show y.2 = 0 by nlinarith
theorem radius_smooth : SmOn radius {y : Plane | y ≠ 0} :=
  fun _ hy ↦ (((contDiffAt_fst.pow 2).add $ contDiffAt_snd.pow 2).sqrt
    (sum_sq_pos hy).ne').contDiffWithinAt
theorem contDiffOn_radialProfile :
    SmOn (radialProfile d) {y : Plane | y ≠ 0} :=
  (radius_smooth.rpow_const_of_ne fun _ hy ↦ (sqrt_pos.2 (sum_sq_pos hy)).ne').smul contDiffOn_const
theorem radialProfile_smul (ha : 0 < a) y :
    radialProfile d (a • y) = a ^ d • radialProfile d y := by
  rw [radialProfile, radius_smul ha, mul_rpow ha.le (radius_nonneg _), mul_smul]
  rfl
end
def scaledRadial (n : ℕ) : LinR SpaceTime Plane :=
  Q n ^ (-(1 / 2 : ℝ)) • radialProjection
theorem radialProjection_eq_sqrt_smul n p :
    radialProjection p = sqrt (Q n) • scaledRadial n p := by
  simp only [scaledRadial, _root_.smul_apply, smul_smul, sqrt_eq_rpow, ← rpow_add (Q_pos n)]
  norm_num

theorem S_ge_one {n} (hn : 1 ≤ n) : 1 ≤ S n := by
  simp_all [S]
abbrev bandGrowth (n : ℕ) := max 1 (S n)
theorem bandGrowth_eq {n} (hn : 1 ≤ n) : bandGrowth n = S n :=
  max_eq_right (S_ge_one hn)
/-- The dyadic chart scale is shared by mean, modal, and residual jets. -/
abbrev bandContext {D : Type*} (N : ℕ) (U : Set D) :=
  JetContext.band N (fun _ ↦ U) Q bandGrowth Q_pos (fun _ _ ↦ le_max_left ..)

abbrev ChartJets {ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (U : Set D) (band : ι → ℕ) (gain : Nseq) (f : ι → D → E) :=
  ((bandContext N U).reindex band).GainJets gain f

def timeProfile : LinR SpaceTime Plane :=
  (fst ℝ ℝ Space).smulRight timeDirection
@[simp] theorem timeProfile_apply p : timeProfile p = p.1 • timeDirection := rfl
section
variable (j)
def coordinateProjection : LinR SpaceTime ℝ :=
  (projection j).comp $ snd ℝ ℝ Space
@[simp] theorem coordinateProjection_apply p :
    coordinateProjection j p = p.2 j := rfl
end
section
variable (h)
section
variable (n)
def physicalSlowLinear : LinR SpaceTime R2 :=
  (-Q n ^ (-1 : ℝ) • fst ℝ ℝ Space).prod (Q n ^ (-D h) • coordinateProjection 2)

section
variable (p)
def physicalSlow :=
  physicalSlowLinear h n p + (Q n ^ (-1 : ℝ), 0)

@[simp] theorem physicalSlow_apply :
    physicalSlow h n p = ((1 - p.1) / Q n, p.2 2 / Q n ^ D h) := by
  simp [physicalSlow, physicalSlowLinear, rpow_neg (Q_pos n).le]
  grind
end

end
/-- The torus coordinates of the cover, in the same radial units as the lift. -/
def bandTorus (n : ℕ) (p : SpaceTime) : Plane :=
  (Lambda ^ index h n * Q n ^ (radialExponent h / 2)) •
    radialProfile (radialExponent h) (scaledRadial n p) + Tg ^ index h n • timeProfile p

theorem bandTorus_eq n p :
    bandTorus h n p =
      (cover ^ index h n) (absoluteGraph h (radius (radialProjection p)) p.1 (p.2 2)).2 := by
  rw [bandTorus, timeProfile_apply, ← smul_smul,
    show Q n ^ (radialExponent h / 2) = sqrt (Q n) ^ radialExponent h by
      rw [sqrt_eq_rpow, ← rpow_mul (Q_pos n).le]
      ring_nf,
    ← radialProfile_smul _ (sqrt_pos.2 (Q_pos n)), ← radialProjection_eq_sqrt_smul]
  simp only [radialProfile, map_add, map_smul, cover_pow_radialDirection, cover_pow_timeDirection, smul_smul, mul_comm]

def commonLift (n : ℕ) (p : SpaceTime) : CartesianPoint :=
  ((scaledRadial n p, physicalSlow h n p), bandTorus h n p)

theorem commonLift_smoothAt n {p}
    (hp : scaledRadial n p ≠ 0) : SmAt (commonLift h n) p := by
  let L := scaledRadial n
  have hr := ((contDiffOn_radialProfile (radialExponent h)).contDiffAt_open axisFree_open hp).comp p
    L.contDiff.contDiffAt
  exact (L.contDiff.contDiffAt.prodMk
    ((physicalSlowLinear h n).contDiff.add contDiff_const).contDiffAt).prodMk
      ((hr.const_smul _).add (timeProfile.contDiff.contDiffAt.const_smul _))
end

theorem bandRadial_norm_le {h} {n i} (hh : 0 ≤ h) (hn : 4 ≤ n)
    (hi : i ≤ nativeIndex h n) :
    ‖Lambda ^ i * Q n ^ (radialExponent h / 2)‖ ≤ epsilon h n ^ (-kappa) := by
  rw [norm_of_nonneg (mul_nonneg (pow_nonneg Lambda_pos.le _) (rpow_nonneg (Q_pos n).le _))]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans Lambda_two_lt.le) hi)
    (rpow_nonneg (Q_pos n).le _)).trans ((radialCoefficient_bounds h hh hn).2.trans
      (mul_le_of_le_one_right (rpow_nonneg (epsilon_pos h n).le _)
        (rpow_le_one_of_one_le_of_nonpos (S_ge_one (by omega)) (neg_nonpos.mpr rho_pos.le))))

def graphLoss (m : ℕ) : ℝ := (m : ℝ) * ((m : ℝ) + 2)
/-- In band units the positive derivatives of the lift are controlled, even though
the torus values themselves need not be bounded. -/
theorem commonLift_deriv_jets {h} (hh : 0 ≤ h) (hh1 : h ≤ 1 / 2)
    (ha : 0 < a) :
    ((bandContext 4 (univ : Set SpaceTime)).on_patch
      (fun n ↦ {p | scaledRadial n p ∈ annulus a b})).GainJets
      (fun m ↦ -((m : ℝ) + 2)) (fun n ↦ fderiv ℝ (commonLift h n)) := by
  refine WeightedJets.of_order Q_le_one (fun _ _ h ↦ by simp_all)
    (fun _ _ _ ↦ zero_le_one) (fun n p hp ↦
      (commonLift_smoothAt h n $ annulus_axisFree ha hp.2.2).fderiv_right (by simp)) fun m ↦ ?_
  have hf := contDiffOn_radialProfile (radialExponent h)
  obtain ⟨C, hC, hb⟩ := compact_jet_bound axisFree_open hf (isCompact_annulus a b) (annulus_axisFree ha) (m + 1)
  refine ⟨C + ‖timeProfile‖, by positivity, 0, fun n p ⟨_, hn, hp⟩ ↦ ?_⟩
  simp only [norm_iteratedFDeriv_fderiv, neg_neg, pow_zero, mul_one]
  have hq := Q_pos n
  have hpow {d e : ℝ} (h : d ≤ e) :=
    rpow_le_rpow_of_exponent_ge hq (Q_le_one n) h
  have hcoord j : ‖coordinateProjection j‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun z ↦
      by simpa using (PiLp.norm_apply_le z.2 j).trans (_root_.norm_snd_le z)
  let L := scaledRadial n
  let A := L.prod (physicalSlowLinear h n)
  let v : Plane × R2 := (0, (Q n ^ (-1 : ℝ), 0))
  have hL : ‖L‖ ≤ Q n ^ (-1 : ℝ) := by
    simp [L, scaledRadial, norm_smul, norm_of_nonneg (rpow_nonneg hq.le _)]
    exact (mul_le_of_le_one_right (by positivity) (by
      change ‖(coordinateProjection 0).prod (coordinateProjection 1)‖ ≤ 1
      aesop)).trans
        (hpow (by norm_num))
  have hD : ‖A‖ ≤ Q n ^ (-1 : ℝ) := by
    simp only [A, physicalSlowLinear, opNorm_prod, Prod.norm_def, max_le_iff, norm_smul,
      norm_neg, norm_of_nonneg (rpow_nonneg hq.le _)]
    exact ⟨hL, mul_le_of_le_one_right (by positivity) (norm_fst_le ..),
      (mul_le_of_le_one_right (by positivity) (hcoord 2)).trans (hpow (by unfold D
                                                                          linarith))⟩
  have hsm := hf.contDiffAt_open axisFree_open (annulus_axisFree ha hp)
  have hrad := hsm.comp p L.contDiff.contDiffAt
  let i := index h n
  let c := Lambda ^ i * Q n ^ (radialExponent h / 2)
  rw [show commonLift h n = fun z ↦ (A z + v, bandTorus h n z) from
    funext fun z ↦ by simp [A, L, v, commonLift, physicalSlow]]
  refine JetBounds.prod_jet_le (A.contDiff.add contDiff_const).contDiffAt
    ((hrad.const_smul c).add (timeProfile.contDiff.contDiffAt.const_smul _))
    ((show ‖jDeriv _ (A · + v) p‖ ≤ ‖A‖ by
      simpa only [jDeriv, fun_iteratedFDeriv_add_apply A.contDiff.contDiffAt contDiffAt_const,
        iteratedFDeriv_const_of_ne m.succ_ne_zero, Pi.zero_apply, add_zero] using
        ParametricKernelBounds.norm_iteratedFDeriv_linear_le A _ m.succ_pos p).trans (hD.trans
      ((hpow (by linarith)).trans (le_mul_of_one_le_left (by positivity) (by linarith [norm_nonneg timeProfile])))))
    ((JetBounds.add_jet_le (hrad.const_smul c) (timeProfile.contDiff.contDiffAt.const_smul _)).trans ?_)
  rw [JetBounds.norm_const_smul_jet hrad, JetBounds.norm_const_smul_jet timeProfile.contDiff.contDiffAt, add_mul]
  refine add_le_add ?_ ((mul_le_mul (by
    rw [norm_of_nonneg (pow_nonneg Tg_pos.le _)]
    exact (pow_le_pow_right₀ Tg_one_lt.le (index_le_native h n)).trans $
      ((native_power_bounds h hh hn).1.trans (div_le_self (by positivity)
        (S_ge_one (le_trans (by decide : 1 ≤ 4) hn)))).trans (hpow (by linarith))) (ParametricKernelBounds.norm_iteratedFDeriv_linear_le _ _ m.succ_pos _)
    (norm_nonneg _) (by positivity)).trans_eq (mul_comm ..))
  calc
    _ ≤ Q n ^ (-1 : ℝ) * (C * (Q n ^ (-1 : ℝ)) ^ (m + 1)) :=
      mul_le_mul ((bandRadial_norm_le hh hn (index_le_native h n)).trans (by
      rw [epsilon, ← rpow_mul hq.le]
      exact hpow (by unfold kappa
                     nlinarith))) ((JetBounds.linear_jet_bound_at L hsm).trans
        (by bound)) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [← rpow_mul_natCast hq.le, mul_left_comm, ← rpow_add hq]
      simp only [JetContext.on_patch]
      push_cast
      ring

section
variable (c : ℝ)
section
variable (t : ℝ)
@[simp] theorem norm_character : ‖character c t‖ = 1 := by
  simpa [character, phaseFactor, mul_right_comm] using norm_exp_ofReal_mul_I (c * t)
end
theorem norm_character_jet m t :
    ‖jDeriv m (character c) t‖ = |c| ^ m := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h n : iteratedDeriv n (character c) = (phaseFactor c ^ n * character c ·) := by
    induction n with
    | zero => simp
    | succ n ih => simp [iteratedDeriv_succ, ih, fun t ↦ (character_hasDerivAt c t).deriv, pow_succ, mul_assoc]
  simp [h, phaseFactor]
end
theorem slow_power_absorption (a : ℝ) : ∃ C, 0 < C ∧ ∀ n,
    Q n * S n ^ a ≤ C := by
  obtain ⟨C, hC, hCb⟩ := (isBounded_range_of_tendsto _ $ by simpa [epsilon] using slow_power_epsilon_tendsto_zero (h := 1) (by norm_num) a 1 $ by norm_num).exists_pos_norm_le
  refine ⟨C, hC, fun n ↦ ?_⟩
  rw [mul_comm]
  exact (le_norm_self _).trans (hCb _ (mem_range_self n))
end PhysicalGraphBounds
-- === NavierStokes.PhysicalWaveSum ===
namespace PhysicalWaveSum
open ChartScales Fintype Real SquaredPartition Int
variable {E F : Type*} {b a : ℝ}
abbrev Label := SlotColoring.Label
section
variable (D) (L : Label)
def labelRegion :=
  tsupport (dyadicMask (L.1 : ℤ)) ×ˢ
    tsupport (physicalSlowMask D L.1 L.2.1)
theorem labelRegion_closed : IsClosed $ labelRegion D L :=
  isClosed_closure.prod isClosed_closure
theorem physicalMask_support_subset :
    support (fun z ↦ PartitionedCovariance.physicalMask D L z.1 z.2) ⊆
      labelRegion D L := by
  intro z hz
  obtain ⟨hd, hs⟩ := mul_ne_zero_iff.mp hz
  exact ⟨subset_tsupport _ hd, subset_tsupport _ hs⟩
end
variable {z : ℝ × SlowPoint}
section
variable {D}
theorem labelRegion_band {L} (hz : z ∈ labelRegion D L) :
    Q L.1 / 2 ≤ z.1 ∧ z.1 ≤ 2 * Q L.1 := by
  simpa [dyadicMask_tsupport, integerQ_nat]
    using hz.1
theorem logCoordinate_in_band {q} (hq : 0 < q) {n}
    (hlo : Q n / 2 ≤ q) (hhi : q ≤ 2 * Q n) :
    logCoordinate q ∈ Icc ((n : ℝ) - 1) ((n : ℝ) + 1) := by
  have hQ := Q_pos n
  have h2 : 0 < log 2 := by positivity
  have hlogQ : log (Q n) = -(n : ℝ) * log 2 := by
    rw [← integerQ_nat, log_integerQ]
    simp
  have hl := log_le_log (div_pos hQ (by norm_num : (0 : ℝ) < 2)) hlo
  have hu := log_le_log hq hhi
  let e0 := (by norm_num : (2 : ℝ) ≠ 0)
  rw [log_div hQ.ne' e0, hlogQ] at hl
  rw [log_mul e0 hQ.ne', hlogQ] at hu
  rw [mem_Icc, logCoordinate, le_div_iff₀ h2, div_le_iff₀ h2]
  grind
end
def preterminal : Set SpaceTime := {w | w.1 < 1}
theorem preterminal_open : IsOpen preterminal := isOpen_lt continuous_fst continuous_const
def physicalQ h (w : SpaceTime) :=
  SimilarityProfile.q h $ profilePoint w.1 w.2
variable {w : SpaceTime}
section
variable {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hw : w ∈ preterminal)
include hh hh1 hw
theorem physicalQ_pos : 0 < physicalQ h w :=
  SimilarityProfile.q_pos hh hh1 hw
theorem physicalQ_smoothAt : SmAt (physicalQ h) w :=
  (SimilarityProfile.q_smoothAt (p := profilePoint w.1 w.2) hh hh1 hw).comp w
    contDiff_profilePoint.contDiffAt
end
theorem closed_property_on_tsupport {X Y} [Zero E] [TopologicalSpace X] [TopologicalSpace Y] {f : X → E} {g : X → Y} {U} (hU : IsOpen U) {x} (hx : x ∈ U) (hg : ContinuousAt g x) {S} (hS : IsClosed S) (hs : ∀ y ∈ U, f y ≠ 0 → g y ∈ S) (ht : x ∈ tsupport f) : g x ∈ S := by
  by_contra ho
  exact (notMem_tsupport_iff_eventuallyEq.mpr $ by
      filter_upwards [hU.mem_nhds hx, hg $ hS.isOpen_compl.mem_nhds ho] with y hy hys
      by_contra hfy
      simp_all) ht
end PhysicalWaveSum
end NavierStokes
end
