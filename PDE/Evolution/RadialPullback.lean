import PDE.JetAlgebra.WeightedClasses
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Radial pullbacks and polynomial jets

Transport primitives in power charts `R ↦ R^d` with Jacobian normalization and jet bounds, and
domains with polynomially growing jet envelopes.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped BigOperators ContDiff Topology
open Filter Function MeasureTheory Set ContinuousLinearMap FlatCutoff Real
section
variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open PhaseJetBounds
-- === NavierStokes.RadialPullback ===
namespace RadialPullback
open WeightedRadialPrimitive RadialAlias TransportPrimitive intervalIntegral RadialSplit JetBounds
variable {R U x : ℝ}
def positiveRadius ℓ x :=
  ℓ + (x - ℓ) * smoothTransition ((x - ℓ) / ℓ)
theorem positiveRadius_contDiff ℓ : Sm $ positiveRadius ℓ := by
  unfold Sm positiveRadius
  fun_prop
theorem positiveRadius_eq_self {ℓ x} (hℓ : 0 < ℓ) (hx : 2 * ℓ ≤ x) :
    positiveRadius ℓ x = x := by
  rw [positiveRadius, smoothTransition.one_of_one_le]
  all_goals grind [one_le_div hℓ]
theorem positiveRadius_mem (h : 0 < ℓ) : ℓ ≤ positiveRadius ℓ x ∧ positiveRadius ℓ x ≤ max ℓ x := by
  unfold positiveRadius
  by_cases x ≤ ℓ
  simp [*, smoothTransition.zero_of_nonpos, div_nonpos_of_nonpos_of_nonneg, le_of_lt h]
  constructor
  all_goals nlinarith [le_max_right ℓ x, smoothTransition.le_one $ (x - ℓ) / ℓ, smoothTransition.nonneg $ (x - ℓ) / ℓ]
theorem positiveRadius_pos {ℓ} (hℓ : 0 < ℓ) x : 0 < positiveRadius ℓ x := lt_of_lt_of_le hℓ (positiveRadius_mem hℓ).1
def powerChart (d a R : ℝ) := positiveRadius (a / 4) R ^ d
def inverseChart (d a : ℝ) := powerChart d⁻¹ (a ^ d)
def radialJacobian (d R : ℝ) := d * R ^ (d - 1)
variable {a : ℝ}
theorem radialJacobian_ne (hd : 0 < d) (hR : 0 < R) :
    radialJacobian d R ≠ 0 := by
  unfold radialJacobian
  positivity
section
variable (ha : 0 < a)
include ha
theorem powerChart_contDiff d :
    Sm $ powerChart d a :=
  (positiveRadius_contDiff _).rpow_const_of_ne
    (ne_of_gt $ positiveRadius_pos (by positivity) ·)
theorem inverseChart_contDiff d :
    Sm $ inverseChart d a :=
  powerChart_contDiff (by positivity) _
theorem powerChart_eq (hR : a / 2 ≤ R) d :
    powerChart d a R = R ^ d := by
  rw [powerChart, positiveRadius_eq_self]
  all_goals linarith

theorem inverseChart_eq (hU : a ^ d ≤ U) :
    inverseChart d a U = U ^ d⁻¹ :=
  powerChart_eq (by positivity) (by linarith [rpow_pos_of_pos ha d]) _
end
section
variable {d : ℝ} (ha : 0 < a) (hd : 0 < d)
include ha hd
theorem inverseChart_rpow (hU : a ^ d ≤ U) :
    inverseChart d a U ^ d = U :=
  inverseChart_eq ha hU ▸ rpow_inv_rpow (by linarith [rpow_pos_of_pos ha d]) hd.ne'
theorem powerChart_lt_left (hR : R < a) :
    powerChart d a R < a ^ d :=
  rpow_lt_rpow (positiveRadius_pos (by positivity) R).le
    (lt_of_le_of_lt (positiveRadius_mem $ by positivity).2 $ max_lt (by linarith) hR) hd
end

variable {X E V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RadialSplit X E] [NormedAddCommGroup V] [NormedSpace ℝ V]
def liftChart (φ : Rfn) (z : X) : X := point (φ $ radius z) $ tail z
theorem liftChart_contDiff {φ} (hphi : Sm φ) :
    Sm $ liftChart (X := X) φ := by
  unfold Sm liftChart point radius tail
  fun_prop

@[simp] theorem radius_liftChart φ (z : X) : radius (liftChart φ z) = φ (radius z) := radius_point ..
@[simp] theorem tail_liftChart φ (z : X) : tail (liftChart φ z) = tail z := tail_point ..
def sourceMultiplier d a U := (radialJacobian d $ inverseChart d a U)⁻¹
def normalizeSource d a (g : X → V) z :=
  sourceMultiplier d a (radius z) • g (liftChart (inverseChart d a) z)
section
variable {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
include ha hd
theorem sourceMultiplier_contDiff :
    Sm $ sourceMultiplier d a := by
  have h U : 0 < inverseChart d a U := rpow_pos_of_pos (positiveRadius_pos (by positivity) U) _
  have := inverseChart_contDiff ha d
  unfold Sm sourceMultiplier radialJacobian
  fun_prop (disch :=
    intro x
    have := h x
    positivity)
theorem normalizeSource_contDiff
    {g : X → V} (hg : Sm g) : Sm $ normalizeSource d a g :=
  ((sourceMultiplier_contDiff ha hd).comp contDiff_radius).smul
    $ hg.comp $ liftChart_contDiff $ inverseChart_contDiff ha d
theorem normalized_radial_integral (hR : a ≤ R)
    {g : X → V} (hg : Sm g) M U0 v Y :
    (∫ U in a ^ d..R ^ d, normalizeSource d a g (point U $ Y + (M * (U - U0)) • v)) =
      ∫ s in a..R, g (point s $ Y + (M * (s ^ d - U0)) • v) := by
  have hspos s (hs : s ∈ uIcc a R) : 0 < s := lt_of_lt_of_le ha $ by simp_all
  refine (integral_deriv_smul_comp (f' := radialJacobian d)
    (hasDerivAt_rpow_const $ .inl $ ne_of_gt $ hspos · ·) (by unfold radialJacobian
                                                              fun_prop (disch := grind)) $ (normalizeSource_contDiff ha hd hg).continuous.comp $ by fun_prop).symm.trans $ integral_congr ?_
  intro s hs
  have : a ≤ s := by simp_all
  unfold normalizeSource sourceMultiplier liftChart
  simp [inverseChart_eq ha $ rpow_le_rpow ha.le this hd.le, rpow_rpow_inv (le_trans ha.le this) hd.ne', radialJacobian_ne hd $ hspos s hs]
end
def pullback d a (F : X → V) :=
  F ∘ liftChart (powerChart d a)
def physicalCompact d a b M v (g : X → V) :=
  pullback d a $ compactIntegral
    (interiorCutoff (a ^ d) $ b ^ d) M v $ normalizeSource d a g
def physicalCutoff d a b R :=
  interiorCutoff (a ^ d) (b ^ d) $ powerChart d a R
def physicalAlias d a b M v (g : X → V) z :=
  deriv (physicalCutoff d a b) (radius z) •
    totalIntegral M v (normalizeSource d a g) (liftChart (powerChart d a) z)
variable {a : ℝ}
section
variable (ha : 0 < a)
include ha
theorem pullback_contDiff d
    {F : X → V} (hF : Sm F) : Sm $ pullback d a F :=
  hF.comp $ liftChart_contDiff $ powerChart_contDiff ha d
theorem physicalCutoff_contDiff d b :
    Sm $ physicalCutoff d a b :=
  (interiorCutoff_contDiff ..).comp $ powerChart_contDiff ha d

end
section
variable {b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d)
include ha hab hd
theorem deriv_physicalCutoff_zero_left (hR : R < a) : deriv (physicalCutoff d a b) R = 0 := by
  have := rpow_lt_rpow ha.le hab hd
  exact ((hasDerivAt_const R 0).congr_of_eventuallyEq $ eventually_of_mem (Iio_mem_nhds hR) fun x hx ↦ interiorCutoff_zero this $ by linarith [powerChart_lt_left ha hd hx]).deriv
section
variable {g : X → V} (hg : Sm g) (hs : RadiallySupported a b g) (M : ℝ) (v : E)
include hs
theorem normalizeSource_supported :
    RadiallySupported (a ^ d) (b ^ d) $ normalizeSource d a g := by
  intro z hz
  have hr := hs $ right_ne_zero_of_smul hz
  simp at hr
  have := rpow_pos_of_pos ha d
  have := le_of_not_gt fun h ↦ not_lt_of_ge hr.1 $ (powerChart_lt_left this (inv_pos.2 hd) h).trans_eq $ rpow_rpow_inv ha.le hd.ne'
  use this, (rpow_inv_le_iff_of_pos (by linarith) (by linarith) hd).1 $ inverseChart_eq ha this ▸ hr.2
theorem physicalCompact_supported :
    RadiallySupported a b $ physicalCompact d a b M v g := by
  intro z hz
  have habU := rpow_lt_rpow ha.le hab hd
  have hy := compactIntegral_supported (M := M) (v := v) (χ := interiorCutoff _ _)
        (normalizeSource_supported ha hab hd hs)
        (fun u hu ↦ interiorCutoff_zero habU $ by linarith)
        (fun u hu ↦ interiorCutoff_one habU $ by linarith) hz
  simp at hy
  have := le_of_not_gt $ not_lt_of_ge hy.1 ∘ powerChart_lt_left ha hd
  rw [powerChart_eq ha] at hy
  use this, (rpow_le_rpow_iff (by linarith) (by linarith) hd).1 hy.2
  linarith
include hg
theorem physicalCompact_eq_radialIntegral z (hz : a ≤ radius z) :
    physicalCompact d a b M v g z =
      (∫ s in a..radius z, g (point s $ tail z + (M * (s ^ d - radius z ^ d)) • v)) -
      interiorCutoff (a ^ d) (b ^ d) (radius z ^ d) •
        (∫ s in a..b, g (point s $ tail z + (M * (s ^ d - radius z ^ d)) • v)) := by
  have hF := (normalizeSource_contDiff ha hd hg).continuous
  have := normalizeSource_supported ha hab hd hs
  unfold physicalCompact pullback compactIntegral
  simp [pastIntegral_eq_radialInterval hF this, totalIntegral_eq_radialInterval hF this, powerChart_eq ha (le_trans (half_le_self ha.le) hz) d, normalized_radial_integral ha hd _ hg, hz, le_of_lt hab]
end
theorem normalizeSource_eq_formula (hU : 0 < U) {g : X → V} (hs : RadiallySupported a b g) Y :
    normalizeSource d a g (point U Y) = (radialJacobian d $ U ^ d⁻¹)⁻¹ • g (point (U ^ d⁻¹) Y) := by
  by_cases hUa : a ^ d ≤ U
  unfold normalizeSource sourceMultiplier liftChart
  simp [inverseChart_eq ha hUa]
  rw [radial_zero_of_lt $ normalizeSource_supported ha hab hd hs, radial_zero_of_lt hs, smul_zero]
  simpa using (rpow_inv_lt_iff_of_pos hU.le ha.le hd).2 $ lt_of_not_ge hUa
  simp_all
end
section
variable [CompleteSpace V] {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d) {g : X → V} (hg : Sm g) (hs : RadiallySupported a b g) (M : ℝ) (v : E)
include ha hab hd hg hs
theorem physicalAlias_contDiff :
    Sm $ physicalAlias d a b M v g :=
  ((physicalCutoff_contDiff ha d b).iterate_deriv 1 |>.comp contDiff_radius).smul
    $ (totalIntegral_contDiff (normalizeSource_contDiff ha hd hg)
      $ normalizeSource_supported ha hab hd hs).comp $ liftChart_contDiff $ powerChart_contDiff ha d
theorem physicalCompact_contDiff :
    Sm $ physicalCompact d a b M v g :=
  pullback_contDiff ha d $ compactIntegral_contDiff (normalizeSource_contDiff ha hd hg) (normalizeSource_supported ha hab hd hs) _ _ $
    interiorCutoff_contDiff ..
theorem physicalGraphDeriv_physicalCompact_global z :
    rDeriv (physicalCompact d a b M v g) z
        (point 1 ((radialJacobian d (radius z) * M) • v)) =
      g z - physicalAlias d a b M v g z := by
  unfold rDeriv physicalAlias
  rcases lt_or_ge (radius z) a with hza | hz
  simp [radial_zero_of_lt $ radialSupport_fderiv_apply (physicalCompact_supported ha hab hd hs M v) _, radial_zero_of_lt hs, deriv_physicalCutoff_zero_left ha hab hd, hza]
  have hnf := normalizeSource_contDiff ha hd hg
  have hF := hnf.continuous
  have h2 := (half_lt_self ha).trans_le hz
  let J := radialJacobian d $ radius z
  have hp : HasDerivAt (powerChart d a) J $ radius z := (hasDerivAt_rpow_const $ .inl $ by linarith).congr_of_eventuallyEq $ eventually_of_mem (Ioi_mem_nhds h2) fun s hs ↦ powerChart_eq ha hs.le d
  have hns := normalizeSource_supported ha hab hd hs
  have hchi := interiorCutoff_contDiff (a ^ d) $ b ^ d
  have hC := (compactIntegral_contDiff hnf hns M v hchi).diff
  let L := (equiv (X := X)).symm.toContinuousLinearEquiv
  have h1 := HasFDerivAt.hasLineDerivAt (hC $ liftChart (powerChart d a) z).hasFDerivAt $ point 1 $ M • v
  have e t s R : t • M • v + (M * (s - (R + t))) • v = (M * (s - R)) • v := by module
  have hP := powerChart_eq ha h2.le d
  unfold physicalCompact pullback
  rw [((hC $ liftChart _ z).hasFDerivAt.comp z $ L.hasFDerivAt.comp z $ (hp.comp_hasFDerivAt
      z radiusLinear.hasFDerivAt).prodMk tailLinear.hasFDerivAt).fderiv,
    ContinuousLinearMap.comp_apply, show (L.toContinuousLinearMap.comp $ (J • radiusLinear).prod tailLinear)
      (point 1 $ (J * M) • v) = J • point 1 (M • v) by simp [L, point, mul_smul, ← map_smul], map_smul]
  simp [HasLineDerivAt, compactIntegral, radialSlice, pastIntegral_eq_radialInterval hF hns, totalIntegral_eq_radialInterval hF hns, add_assoc, e, liftChart, hP] at h1 ⊢
  simp [J, h1.unique $ (((hF.comp $ by fun_prop).integral_hasStrictDerivAt ..).hasDerivAt.comp_const_add _ 0).sub $ ((hchi.diff _).hasDerivAt.comp_const_add _ 0).smul_const _, liftChart, hP, (show HasDerivAt (physicalCutoff d a b) _ _ from (hchi.diff _).hasDerivAt.scomp _ hp).deriv, normalizeSource, sourceMultiplier, inverseChart_eq ha $ rpow_le_rpow ha.le hz hd.le, rpow_rpow_inv (le_trans ha.le hz) hd.ne', smul_sub, smul_smul, mul_inv_cancel₀ $ radialJacobian_ne hd $ lt_of_lt_of_le ha hz]
end
section
variable {a b d : ℝ} (ha : 0 < a) (hd : 0 < d) (hR : R ∈ Ioo a b) (cL cR : ℝ) (p : ℕ)
include ha hd hR
theorem logWeight_power_forward :
    logWeight (d ^ 2 * cL) (d ^ 2 * cR) (a ^ d) (b ^ d) p (R ^ d) ≤
      (min 1 d ^ p)⁻¹ * logWeight cL cR a b p R := by
  let L := logLength a b
  let x := logPosition a R
  have hp R (hR : 0 < R) : logPosition (a ^ d) (R ^ d) = d * logPosition a R := by
    unfold logPosition
    rw [← div_rpow, log_rpow]
    all_goals positivity
  unfold logWeight
  rw [show logLength .. = d * L from hp _ $ by grind, hp _ $ by grind]
  have hx := logPosition_mem ha hR
  have := delta_pos hx
  have := zeta_pos cL cR hx
  have : delta L x ≤ x ∧ delta L x ≤ L - x := by
    unfold delta
    simp
  have he {c y} (hy : 0 < y) : edge (d ^ 2 * c) (d * y) = edge c y := by
    simp [edge_of_pos, hd, hy, field]
  rw [weight, zeta, ← mul_sub, he hx.1, he $ sub_pos.mpr hx.2, ← zeta, weight, inv_mul_eq_div, div_div, ← mul_pow]
  gcongr
  apply le_min _ $ le_min _ _
  all_goals nlinarith [delta_le_one L x, min_le_left 1 d, min_le_right 1 d]
end
variable (a b : ℝ)

theorem radial_comp_finiteJets_uniform {φ}
    (hphi : Sm φ) m :
    ∃ K, 0 ≤ K ∧ ∀ (F : X → V),
      ∀ z, radius z ∈ Icc a b → SmAt F (liftChart φ z) → ∀ C, 0 ≤ C →
      (∀ i ≤ m, ‖jDeriv i F (liftChart φ z)‖ ≤ C) →
      ∀ j ≤ m, ‖jDeriv j (F ∘ liftChart φ) z‖ ≤ K * C := by
  let e := equiv (X := X)
  choose B hB hb using compact_jet_bound isOpen_univ hphi.contDiffOn isCompact_Icc (subset_univ _) m
  use m.factorial * B ^ m, by bound
  intro F z hz hF C hC hsource j hj
  refine le_of_le_of_eq (comp_prefix_bound_at (liftChart_contDiff hphi).contDiffAt hF
    hC hB hsource (fun i hi him ↦ ?_) hj) ?_
  change ‖iteratedFDeriv ℝ i (e.symm ∘ Prod.map φ id ∘ e) z‖ ≤ B
  rw [e.symm.norm_iteratedFDeriv_comp_left, e.norm_iteratedFDeriv_comp_right]
  exact prod_jet_le (hphi.comp contDiff_fst).contDiffAt contDiff_snd.contDiffAt
    (le_trans (precomp_contraction_at (fst ℝ ℝ E) (norm_fst_le ..) hphi.contDiffAt) $ hb _ hz i him)
    $ le_trans (ParametricKernelBounds.norm_iteratedFDeriv_linear_le (snd ℝ ℝ E) i hi _) $ le_trans (norm_snd_le ..) hB
  ring

end RadialPullback

end

-- === NavierStokes.PhaseJetBounds ===
namespace PhaseJetBounds
open scoped InnerProductSpace
open PiLp WeightedJets
variable {b M : ℝ}
structure Domain (ι E : Type*) [NormedAddCommGroup E] where
  scale : ι → ℝ
  carrier : ι → Set E
  isOpen : ∀ i, IsOpen $ carrier i
  one_le_scale : ∀ i, 1 ≤ scale i
  growth : ι → E → ℝ := fun i _ ↦ scale i
  scale_le_growth : ∀ i x, x ∈ carrier i → scale i ≤ growth i x := by
    intros
    exact le_rfl
open Domain

section
variable {ι D : Type*} [NormedAddCommGroup D] (V : Domain ι D)
def Domain.envelope : Domain ι D :=
  { V with growth := fun i _ ↦ scale V i, scale_le_growth := fun _ _ _ ↦ le_rfl }

@[simp] theorem Domain.envelope_growth
    i x : V.envelope.growth i x = scale V i := rfl

end

/-- Weighted jets on an open phase domain. The envelope chooses growth that
depends on the index alone. -/
abbrev Domain.Jets {ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Domain ι D) w (f : ι → D → E) :=
  WeightedJets (.unpatched V.carrier V.growth fun i x hx ↦
    (one_le_scale V i).trans (scale_le_growth V i x hx)) w (fun _ ↦ 0) f

abbrev PolynomialJets {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (D : Domain ι E) (f : ι → E → F) :=
  D.envelope.Jets (fun _ _ ↦ 1) f

theorem _root_.NavierStokes.UniformlyBoundedJets.polynomial
    {ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Domain ι D} {f : ι → D → E}
    (hf : UniformlyBoundedJets V.carrier f) : PolynomialJets V f :=
  hf.restrict_growth (fun _ ↦ subset_rfl) (fun i _ _ ↦ V.one_le_scale i)

namespace Domain.Jets
variable {ι D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {V : Domain ι D} {w v : ι → D → ℝ} {f g : ι → D → E} {c : ℝ}

theorem of_order
    (hw : ∀ i x, x ∈ carrier V i → 0 ≤ w i x) (hs : ∀ i, SmOn (f i) $ carrier V i)
    (hb : ∀ j, ∃ A ≥ 0, ∃ p, ∀ i x, x ∈ carrier V i →
      ‖jDeriv j (f i) x‖ ≤ A * growth V i x ^ p * w i x) : Jets V w f :=
  WeightedJets.of_order (fun _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (hw · · ·.1)
    (fun i _ hx ↦ (hs i).contDiffAt_open (isOpen V i) hx.1) $ by simpa [JetContext.carrier] using hb

theorem of_envelope (hf : Jets V.envelope w f) : Jets V w f :=
  restrict_growth hf (fun _ ↦ subset_rfl)
    (scale_le_growth V · · ·.1)
section
variable (hf : Jets V w f)
include hf
theorem smooth i : SmOn (f i) $ carrier V i :=
  hf.smooth_on i
theorem congr (he : ∀ i, EqOn (f i) (g i) $ carrier V i) :
    Jets V w g :=
  congr_on hf V.isOpen he
end
theorem polynomial_smul {a : ι → D → ℝ} (hf : Jets V w f)
    (ha : PolynomialJets V a) :
    Jets V w fun i x ↦ a i x • f i x := (of_envelope ha).smul_unit hf
theorem sqrt {g} (hg : Jets V w g) (hw : ∀ i x, x ∈ carrier V i → 0 < w i x) (hc : 0 < c) (hlower : ∀ i x, x ∈ carrier V i → c * w i x ≤ g i x) :
    Jets V (fun i x ↦ sqrt $ w i x) fun i x ↦ sqrt $ g i x := by
  simpa [sqrt_eq_rpow, Pi.zero_def] using rpow hg
    one_half_lt_one.le hc
    (hw · · ·.1) (hlower · · ·.1)
end Domain.Jets

section
variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {D : Domain ι E} {f : ι → E → F}
namespace PolynomialJets
theorem restrict_reindex {κ} {V : Domain κ E} (hf : PolynomialJets D f) (a : κ → ι)
    (hscale : ∀ i, D.scale (a i) ≤ V.scale i)
    (hsubset : ∀ i, V.carrier i ⊆ D.carrier (a i) := by exact fun _ ↦ subset_rfl) :
    PolynomialJets V (f ∘ a) :=
  (hf.reindex a).restrict_growth (fun i _ hx ↦ ⟨hsubset i hx.1, trivial⟩)
    (fun i _ _ ↦ hscale i)

theorem linear (L : LinR E F) {C m} (hC : 1 ≤ C)
    (h : ∀ i x, x ∈ carrier D i → ‖L x‖ ≤ C * scale D i ^ m) :
    PolynomialJets D fun _ x ↦ L x := by
  have := norm_nonneg L
  refine Jets.of_order (by simp) (fun _ ↦ L.contDiff.contDiffOn) fun n ↦ ⟨C + norm L, by linarith, m, fun i x hx ↦ ?_⟩
  simp
  have := one_le_pow₀ (n := m) $ one_le_scale D i
  cases n
  simp
  nlinarith [h i x hx]
  exact le_trans (ParametricKernelBounds.norm_iteratedFDeriv_linear_le L _ (by omega) _) $ by nlinarith
variable (c : ι → F) {C : ℝ}
theorem const {m} (hC : 1 ≤ C)
    (hc : ∀ i, ‖c i‖ ≤ C * scale D i ^ m) :
    PolynomialJets D fun i _ ↦ c i :=
  index_const (fun _ _ _ ↦ zero_le_one) (by linarith)
    fun _ i _ _ ↦ by aesop
end PolynomialJets
theorem PolynomialJets.comp_family {D'} {f : ι → F → G}
    (hf : PolynomialJets D' f) {g : ι → E → F} (hg : PolynomialJets D g)
    (hscale : ∀ i, D'.scale i = D.scale i)
    (hmap : ∀ i, MapsTo (g i) (D.carrier i) (D'.carrier i)) :
    PolynomialJets D (fun i x ↦ f i (g i x)) :=
  hg.comp_pullback hf id (fun i _ hx ↦ ⟨hmap i hx.1, trivial⟩) fun i _ _ ↦ (hscale i).le

end
open PolynomialJets
namespace PolynomialJets
variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {D : Domain ι E}
theorem inner {f g : ι → E → F}
    (hf : PolynomialJets D f) (hg : PolynomialJets D g) :
    PolynomialJets D fun i x ↦ ⟪f i x, g i x⟫_ℝ := bilinear_unit hf hg $ innerSL ℝ
variable {f : ι → E → ℝ} (hf : PolynomialJets D f)
include hf
theorem inv {b} (hb : 0 < b)
    (hlower : ∀ i, ∀ x ∈ carrier D i, b ≤ |f i x|) :
    PolynomialJets D fun i x ↦ (f i x)⁻¹ :=
  WeightedJets.inv hf
    hb (hlower · · ·.1)
end PolynomialJets
variable {ι : Type*}
section
variable {P : Type*} [NormedAddCommGroup P]
def Domain.slot (D : Domain ι P) {V : ι → Set ℝ} (hV : ∀ i, IsOpen $ V i) :
    Domain ι (P × ℝ) where
  scale := scale D
  carrier i := carrier D i ×ˢ V i
  isOpen i := (isOpen D i).prod $ hV i
  one_le_scale := one_le_scale D
theorem PolynomialJets.slot_snd [NormedSpace ℝ P]
    {D : Domain ι P} {V : ι → Set ℝ} {hV : ∀ i, IsOpen (V i)} {A m} (hA : 1 ≤ A)
    (h : ∀ i v, v ∈ V i → abs v ≤ A * scale D i ^ m) :
    PolynomialJets (slot D  hV) fun _ z ↦ z.2 :=
  linear (snd ℝ P ℝ) hA fun i z hz ↦ by simpa [slot] using h i z.2 hz.2
end
theorem PolynomialJets.lift_slot {P F} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D} {f : ι → P → F} (hf : PolynomialJets D f)
    {V : ι → Set ℝ} (hV : ∀ i, IsOpen $ V i) :
    PolynomialJets (slot D  hV) fun i z ↦ f i z.1 :=
  restrict (precomp_linear hf $ fst ℝ P ℝ)
    (fun _ _ hz ↦ ⟨hz.1.1, trivial⟩) rfl rfl
end PhaseJetBounds

end NavierStokes
end
