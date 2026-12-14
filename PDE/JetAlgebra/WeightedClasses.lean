import PDE.JetAlgebra.WeightedJets
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Transport primitives and weighted function classes

Primitives along characteristic lines with smoothness and cutoffs, strip data and weighted jet
classes with band bounds, and weighted primitives with flat-edge and distance weights.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped BigOperators ContDiff Topology
open Filter Function MeasureTheory Set ContinuousLinearMap FlatCutoff LocalizedMomentRepair Real
section
variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

-- === NavierStokes.TransportPrimitive ===
namespace HarmonicResidual
variable {D : Type*}
abbrev liftDomain (U : Set D) : Set (D × ℝ) := Prod.fst ⁻¹' U
theorem liftDomain_open [TopologicalSpace D] {U : Set D} (hU : IsOpen U) : IsOpen (liftDomain U) :=
  hU.preimage continuous_fst
end HarmonicResidual

namespace TransportPrimitive
open Eventually RadialAlias intervalIntegral RadialSplit SmoothParameterIntegral HarmonicResidual
variable {a b c : ℝ}
universe u
variable {H G : Type u} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup G] [NormedSpace ℝ G]
def parameterDerivative (g : H × ℝ → G) z :=
  (rDeriv g z).comp $ inl ℝ H ℝ
theorem continuous_parameter_slice {U} {f : H × ℝ → G} (hf : ContinuousOn f $ liftDomain U) {x} (hx : x ∈ U) :
    Continuous fun θ ↦ f (x, θ) :=
  hf.comp_continuous (by fun_prop) fun _ ↦ hx
theorem parameterIntegral_hasFDerivAtOn {U : Set H} (hU : IsOpen U) {f : H × ℝ → G} (hf : SmOn f (liftDomain U)) a b {x} (hx : x ∈ U) :
    HasFDerivAt (fun y ↦ ∫ θ in a..b, f (y, θ))
      (∫ θ in a..b, parameterDerivative f (x, θ)) x := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [Pi.neg_def, integral_symm b a] using (this b a (le_of_not_ge hab)).neg
  simp_rw [integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (hasFDerivAt_setIntegral (F := fun y θ ↦ f (y, θ)) hU isCompact_Icc measurableSet_Icc Subset.rfl
    (fun _ hy _ _ ↦ hf.contDiffAt_open (liftDomain_open hU) hy) hx).congr_fderiv $
    setIntegral_congr_fun measurableSet_Icc fun θ _ ↦
      ((hf.contDiffAt_open (liftDomain_open hU) hx).diffAt.hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left x θ)).fderiv
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [RadialSplit X E] [NormedAddCommGroup F] [NormedSpace ℝ F]
section
variable (M : ℝ) (v : E)
def shift (z : X) u :=
  z + point u ((M * u) • v)
section
variable (f : X → F) (z : X)
abbrev shiftIntegral (μ : Measure ℝ) :=
  ∫ u, f (shift M v z u) ∂μ
abbrev pastIntegral :=
  shiftIntegral M v f z (volume.restrict (Iic 0))
abbrev totalIntegral :=
  shiftIntegral M v f z volume
abbrev futureIntegral :=
  shiftIntegral M v f z (volume.restrict (Ioi 0))
abbrev radialSlice r :=
  f $ point r $ tail z + (M * (r - radius z)) • v
end
end
def compactIntegral (χ : Rfn) M v (f : X → F) z :=
  pastIntegral M v f z - χ (radius z) • totalIntegral M v f z
section
variable (M : ℝ) (v : E) (z : X) (u : ℝ)
@[simp] theorem shift_snd :
    tail (shift M v z u) = tail z + (M * u) • v := by
  unfold shift
  simp
@[simp] theorem shift_fst :
    radius (shift M v z u) = radius z + u := by
  unfold shift
  simp
theorem shift_eq :
    shift M v z u = point (radius z + u) (tail z + (M * u) • v) := by
  rw [shift, ← point_add, point_eta]
end
variable {M : ℝ} {v : E} {f : X → F}

theorem radialSlice_continuous (hf : Continuous f) {M v z} :
    Continuous $ radialSlice M v f z := by fun_prop

section
variable [CompleteSpace F] {M : ℝ} {v : E} {f : X → F}
section
variable (hf : Sm f) (hs : RadiallySupported a b f)
include hf hs
theorem shift_jets {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ] :
    let F := fun w ↦ shiftIntegral M v f w μ
    Sm F ∧ ∀ n z, iteratedFDeriv ℝ n F z = shiftIntegral M v (iteratedFDeriv ℝ n f) z μ := by
  dsimp only [shiftIntegral]
  have key {G} [NormedAddCommGroup G] [NormedSpace ℝ G] {h : X → G} (hh : RadiallySupported a b h) z :
      GermEq z (fun w ↦ ∫ u, h (shift M v w u) ∂μ) fun w ↦ ∫ u in Icc (a - radius z - 1) (b - radius z + 1), h (shift M v w u) ∂μ :=
    eventually_of_mem (continuous_radius.continuousAt $ Ioo_mem_nhds (sub_one_lt _) $ lt_add_one _) fun w hw ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by_contra fun h ↦ hu $ by grind [hh h, shift_fst]).symm
  have H {c d} := hasFTaylorSeriesUpToOn_univ_iff.1 $ hasFTaylorSeriesUpToOn_setIntegral (μ := μ) (F := (f $ shift M v · ·)) isOpen_univ (K := Icc c d) isCompact_Icc measurableSet_Icc subset_rfl fun _ _ _ _ ↦ hf.contDiffAt.comp _ $ by
    unfold shift point
    fun_prop
  use contDiff_iff_contDiffAt.2 (H.contDiff.contDiffAt.congr_of_eventuallyEq $ key hs ·)
  intro k z
  rw [((key hs z).iteratedFDeriv ℝ k).self_of_nhds, ← H.eq_iteratedFDeriv $ nat_le_infty k, (key (subset_trans (support_iteratedFDeriv_subset k) $ closure_minimal hs $ isClosed_Icc.preimage continuous_radius) z).eq_of_nhds]
  unfold jet shift
  simp [iteratedFDeriv_comp_add_right]
theorem pastIntegral_contDiff :
    Sm $ pastIntegral M v f := (shift_jets hf hs).1
theorem totalIntegral_contDiff :
    Sm $ totalIntegral M v f := (shift_jets hf hs).1
theorem compactIntegral_contDiff {χ} M v (hchi : Sm χ) :
    Sm $ compactIntegral χ M v f :=
  (pastIntegral_contDiff hf hs).sub $ (hchi.comp contDiff_radius).smul $ totalIntegral_contDiff hf hs
end
end
def cutoff c d u :=
  smoothTransition $ (u - c) / (d - c)
theorem cutoff_contDiff c d : Sm $ cutoff c d :=
  smoothTransition.contDiff.comp $ by fun_prop
section
variable {d u : ℝ} (hcd : c < d)
include hcd
theorem cutoff_zero (hu : u ≤ c) : cutoff c d u = 0 :=
  smoothTransition.zero_of_nonpos $ div_nonpos_of_nonpos_of_nonneg (by linarith) $ by linarith
theorem cutoff_one (hu : d ≤ u) : cutoff c d u = 1 :=
  smoothTransition.one_of_one_le $ (one_le_div $ by linarith).mpr $ by linarith
end
def interiorCutoff a b :=
  cutoff ((2 * a + b) / 3) $ (a + 2 * b) / 3
theorem interiorCutoff_contDiff a b : Sm $ interiorCutoff a b :=
  cutoff_contDiff _ _
section
variable {u} (hab : a < b)
include hab
theorem interiorCutoff_zero (hu : u ≤ (2 * a + b) / 3) :
    interiorCutoff a b u = 0 := cutoff_zero (by linarith) hu
theorem interiorCutoff_one (hu : (a + 2 * b) / 3 ≤ u) :
    interiorCutoff a b u = 1 := cutoff_one (by linarith) hu
end
section
variable (hf : Continuous f) (hs : RadiallySupported a b f) (z : X)
include hs
theorem radial_zero_of_lt {z} (hz : radius z < a) : f z = 0 :=
  notMem_support.mp fun hn ↦ not_lt_of_ge (hs hn).1 hz
theorem shift_vanishes_outside {z u} (hu : u ∉ Icc (a - radius z) (b - radius z)) :
    f (shift M v z u) = 0 := by
  by_contra hn
  have := hs hn
  grind [shift_fst]
theorem pastIntegral_eq_zero_of_le (hz : radius z ≤ a) : pastIntegral M v f z = 0 :=
  integral_Iic_eq_integral_Iio.trans $ setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
    shift_vanishes_outside hs (by grind)
theorem pastIntegral_eq_total_of_ge (hz : b ≤ radius z) : pastIntegral M v f z = totalIntegral M v f z :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ shift_vanishes_outside hs (by grind)
include hf
theorem shifted_integrable :
    Integrable (f $ shift M v z ·) := Continuous.integrable_of_hasCompactSupport (by
      unfold shift
      fun_prop)
    $ .of_support_subset_isCompact isCompact_Icc fun u hu ↦ show u ∈ Icc (a - radius z) (b - radius z) by grind [hs hu, shift_fst]
theorem futureIntegral_eq_total_sub_past :
    futureIntegral M v f z = totalIntegral M v f z - pastIntegral M v f z := eq_sub_of_add_eq' $ integral_Iic_add_Ioi (shifted_integrable hf hs z).integrableOn (shifted_integrable hf hs z).integrableOn
theorem shift_interval t :
    ∫ u in Iic (t - radius z), f (shift M v z u) = ∫ s in a..t, radialSlice M v f z s := by
  have : ∫ u in Iic (a - radius z), f (shift M v z u) = 0 :=
    integral_Iic_eq_integral_Iio.trans $ setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦
      shift_vanishes_outside hs (by grind)
  rw [← sub_zero (∫ u in Iic _, _), ← this, integral_Iic_sub_Iic, ← integral_comp_sub_right]
  simp [shift_eq]
  all_goals exact (shifted_integrable hf hs z).integrableOn
theorem pastIntegral_eq_radialInterval :
    pastIntegral M v f z = ∫ s in a..radius z, radialSlice M v f z s := by
  simpa using shift_interval hf hs z $ radius z
theorem totalIntegral_eq_radialInterval :
    totalIntegral M v f z = ∫ s in a..b, radialSlice M v f z s :=
  (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
    shift_vanishes_outside hs (by grind)).symm.trans $ shift_interval hf hs z b
theorem futureIntegral_eq_radialInterval :
    futureIntegral M v f z = ∫ s in radius z..b, radialSlice M v f z s := by
  rw [futureIntegral_eq_total_sub_past hf hs, pastIntegral_eq_radialInterval hf hs, totalIntegral_eq_radialInterval hf hs, integral_interval_sub_left]
  all_goals exact (radialSlice_continuous hf).intervalIntegrable _ _

end
theorem compactIntegral_supported {χ} (hs : RadiallySupported a b f)
    (hleft : ∀ u ≤ a, χ u = 0) (hright : ∀ u ≥ b, χ u = 1) :
    RadiallySupported a b $ compactIntegral χ M v f := by
  intro z hz
  constructor
  all_goals by_contra! hn
  all_goals simp [compactIntegral, pastIntegral_eq_zero_of_le hs, pastIntegral_eq_total_of_ge hs,
    hleft, hright, le_of_lt hn] at hz
section
variable {M C : ℝ} {v : E} {f : X → F} (hab : a ≤ b) (hf : Continuous f) (hs : RadiallySupported a b f) (hbound : ∀ s ∈ Icc a b, ∀ Y, ‖f (point s Y)‖ ≤ C) (z : X)
include hab hf hs hbound
theorem totalIntegral_norm_le :
    ‖totalIntegral M v f z‖ ≤ C * (b - a) :=
  totalIntegral_eq_radialInterval hf hs z ▸ le_of_le_of_eq (norm_integral_le_of_norm_le_const fun s hs ↦ hbound s (by grind) _) (by simp_all)

end
theorem totalIntegral_directional 
    (hf : ContDiff ℝ 1 f) (hs : RadiallySupported a b f) (hM : M ≠ 0) z :
    totalIntegral M v (directionalDeriv v f) z = -M⁻¹ • totalIntegral M v (slowDeriv f) z := by
  have hc {w} := (hf.continuous_fderiv one_ne_zero).clm_apply $ continuous_const (y := w)
  have h1 := shifted_integrable (M := M) (v := v) hc (radialSupport_fderiv_apply hs $ point 1 0) z
  have h2 : Integrable fun u ↦ M • directionalDeriv v f (shift M v z u) :=
    (shifted_integrable hc (radialSupport_fderiv_apply hs _) _).smul _
  have := integral_eq_zero_of_hasDerivAt_of_integrable ?_ (h1.add h2)
    $ shifted_integrable (M := M) (v := v) hf.continuous hs z
  rw [integral_add' h1 h2, MeasureTheory.integral_smul] at this
  rw [neg_smul, ← smul_neg, eq_inv_smul_iff₀ hM]
  exact eq_neg_of_add_eq_zero_right this
  intro u
  convert (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt u $ ((hasDerivAt_id u).smul_const $ point 1 $ M • v).const_add z using 1
  all_goals simp [comp_def, directionalDeriv, shift, ← map_smul, ← map_add, smul_smul, mul_comm]
end TransportPrimitive

-- === NavierStokes.WeightedClasses ===
namespace WeightedClasses
open WeightedJets
 section

/-- The scale assumptions shared by the open, moving, and slow strip contexts. -/
structure JetScaleBounds (epsilon slow : Nseq) : Prop where
  eps_pos : ∀ n, 0 < epsilon n
  eps_le_one : ∀ n, epsilon n ≤ 1
  slow_ge_one : ∀ n, 1 ≤ slow n

structure StripData (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  domain : Set D
  isOpen_domain : IsOpen domain
  epsilon : Nseq
  slow : Nseq
  scaleBounds : JetScaleBounds epsilon slow
  delta : D → ℝ
  delta_pos : ∀ x ∈ domain, 0 < delta x
  zeta : D → ℝ
  zeta_smooth : SmOn zeta domain
  zeta_nonneg : ∀ x ∈ domain, 0 ≤ zeta x

abbrev StripData.epsilon_pos (t : StripData D) := t.scaleBounds.eps_pos
abbrev StripData.epsilon_le_one (t : StripData D) := t.scaleBounds.eps_le_one
abbrev StripData.one_le_slow (t : StripData D) := t.scaleBounds.slow_ge_one
section
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (s : StripData Y)
abbrev StripData.on 
    (φ : X → Y)
    (U : Set X) (hU : IsOpen U) (hphi0 : SmOn φ U) (hmap : MapsTo φ U s.domain) : StripData X where
  domain := U
  isOpen_domain := hU
  epsilon := s.epsilon
  slow := s.slow
  scaleBounds := s.scaleBounds
  delta x := s.delta (φ x)
  delta_pos _ hx := s.delta_pos _ (hmap hx)
  zeta x := s.zeta (φ x)
  zeta_smooth := s.zeta_smooth.comp hphi0 hmap
  zeta_nonneg _ hx := s.zeta_nonneg _ (hmap hx)
def StripData.pullback 
    (L : LinR X Y) : StripData X :=
  s.on L (L ⁻¹' s.domain) (s.isOpen_domain.preimage L.continuous) L.contDiff.contDiffOn
    (fun _ hx ↦ hx)
end

variable (s : StripData D)

abbrev StripData.waveWeight (P : D → ℝ) (x : D) := sqrt (s.zeta x) * P x

section
variable (n : ℕ) (x : D)
def StripData.growth :=
  s.slow n * max 1 (s.delta x)⁻¹
theorem StripData.slow_le_growth :
    s.slow n ≤ s.growth n x := le_mul_of_one_le_right (zero_le_one.trans $ s.one_le_slow n)
    $ le_max_left _ _
end
/-- Keep the band index as a projection, so changing or adding labels does not
change the scale or growth. -/
abbrev StripData.jetContext {ι : Type*} (band : ι → ℕ) (K : ι → Set D) :
    JetContext ι D :=
  { domain := fun _ ↦ s.domain, patch := K, growth := s.growth ∘ band,
    scale := s.epsilon ∘ band, scale_pos := fun i ↦ s.epsilon_pos (band i)
    growth_ge_one := fun i _ _ ↦ one_le_mul_of_one_le_of_one_le (s.one_le_slow (band i)) (le_max_left ..) }

abbrev StripData.Jets {ι : Type*} (band : ι → ℕ) (K : ι → Set D)
    (w : ι → D → ℝ) (α : ℝ) (f : ι → D → E) :=
  WeightedJets (s.jetContext band K) w (fun _ ↦ -α) f

/-- A uniform polynomial bound on the scalar coefficients of the bands. -/
def BandBound (β : ℝ) (a : Nseq) :=
  ∃ A ≥ 0, ∃ p : ℕ, ∀ n, ‖a n‖ ≤ A * s.epsilon n ^ β * s.slow n ^ p

theorem BandBound.jets {s} {β} {a} (ha : BandBound s β a)
    {ι : Type*} (band : ι → ℕ) (K : ι → Set D) :
    s.Jets band K (fun _ _ ↦ 1) β (fun i _ ↦ a (band i)) := by
  obtain ⟨A, hA, p, h⟩ := ha
  refine WeightedJets.index_const (p := p) (by simp) hA fun _ i x _ ↦ (h (band i)).trans ?_
  simp
  have := s.slow_le_growth (band i) x
  have := s.one_le_slow (band i)
  have := (s.epsilon_pos (band i)).le
  gcongr

namespace StripData.Jets
variable {ι : Type*} {s : StripData D} {band : ι → ℕ} {K : ι → Set D}
  {w v : ι → D → ℝ} {α β : ℝ} {f g : ι → D → E}

theorem restrict_patch (hf : s.Jets band K w α f) {κ : Type*}
    (a : κ → ι) {V} (hV : ∀ i, V i ⊆ K (a i) := by exact fun _ _ _ ↦ trivial) :
    s.Jets (band ∘ a) V (w ∘ a) α (f ∘ a) :=
  (hf.reindex a).restrict (fun i _ hx ↦ ⟨hx.1, hV i hx.2⟩) rfl rfl

section
variable (hf : s.Jets band K w α f)
include hf

theorem mono_exponent (h : β ≤ α) : s.Jets band K w β f :=
  WeightedJets.mono_gain hf (fun i ↦ s.epsilon_le_one (band i)) (fun _ ↦ h)

abbrev directional v :
    s.Jets band K w α (fun i x ↦ _root_.fderiv ℝ (f i) x v) :=
  WeightedJets.directional hf v

theorem variable_deriv {V} (hV : s.Jets band K 1 β V) :
    s.Jets band K w (α + β) (fun i x ↦ _root_.fderiv ℝ (f i) x (V i x)) := by
  simpa only [Pi.one_apply, StripData.Jets, mul_one, flip_apply, apply_apply, neg_add] using
    (WeightedJets.fderiv hf).bilinear hV (apply ℝ E).flip

theorem bilinear {u} (hu : s.Jets band K v β u) (L : E →L[ℝ] LinR F G) :
    s.Jets band K (fun i x ↦ w i x * v i x) (α + β) (fun i x ↦ L (f i x) (u i x)) := by
  simpa only [StripData.Jets, neg_add] using WeightedJets.bilinear hf hu L
end

section
variable {a : ι → D → ℝ}
theorem smul (ha : s.Jets band K v β a) (hf : s.Jets band K w α f) :
    s.Jets band K (fun i x ↦ v i x * w i x) (β + α) (fun i x ↦ a i x • f i x) :=
  ha.bilinear hf (lsmul ℝ ℝ)
theorem coefficient_smul (ha : s.Jets band K (fun _ _ ↦ 1) β a)
    (hf : s.Jets band K w α f) : s.Jets band K w (β + α) (fun i x ↦ a i x • f i x) := by
  simpa only [one_mul] using ha.smul hf
end
theorem mul {R} [NormedRing R] [NormedAlgebra ℝ R] {a b : ι → D → R}
    (ha : s.Jets band K w α a) (hb : s.Jets band K v β b) :
    s.Jets band K (fun i x ↦ w i x * v i x) (α + β) (fun i x ↦ a i x * b i x) :=
  ha.bilinear hb (ContinuousLinearMap.mul ℝ R)

theorem band_smul {a} (hf : s.Jets band K w α f) (ha : BandBound s β a) :
    s.Jets band K w (α + β) (fun i x ↦ a (band i) • f i x) := add_comm β α ▸ coefficient_smul (ha.jets band K) hf
theorem conj_average {f g}
    (hf : s.Jets band K w α f) (hg : s.Jets band K w α g) :
    s.Jets band K w α (fun i x ↦ 2⁻¹ * (f i x + starRingEnd ℂ (g i x))) :=
  (hf.add (hg.clm (Complex.conjCLE : LinR ℂ ℂ))).clm (ContinuousLinearMap.mul ℝ ℂ 2⁻¹)
end StripData.Jets

abbrev MemClass (s : StripData D) (w : ℕ → D → ℝ) (α : ℝ) (f : ℕ → D → E) :=
  s.Jets id (fun _ ↦ univ) w α f

variable {s} {w : ℕ → D → ℝ} {α : ℝ} {f : ℕ → D → E} in

theorem MemClass.smooth (hf : MemClass s w α f) n : SmOn (f n) s.domain :=
  hf.smooth_on n

section
variable (α : ℝ)
abbrev MeanClass (f : ℕ → D → E) :=
  MemClass s (fun _ x ↦ s.zeta x) α f
abbrev UnweightedClass (f : ℕ → D → E) :=
  MemClass s (fun _ _ ↦ 1) α f
end
namespace MemClass
variable {s} {w v : ℕ → D → ℝ} {α β : ℝ} {f g : ℕ → D → E}
section
variable (hf : MemClass s w α f)
include hf
theorem mono_weight
    (hwv : ∀ n x, x ∈ s.domain → w n x ≤ v n x) : MemClass s v α f :=
  WeightedJets.mono_weight hf fun n x hx ↦ hwv n x hx.1
theorem of_finite_bands N
    (hz : ∀ n ≥ N, ∀ x ∈ s.domain, f n x = 0) : MemClass s w β f := by
  obtain ⟨B, hB, h⟩ := JetBounds.finite_upper (finite_lt_nat N) (s.epsilon · ^ (α - β)) 0
  refine hf.reweight_factor hf.weight_nonneg hB (P := fun i _ ↦ i < N)
    (fun _ i x hx hi ↦ ?_) fun i _ hx hi ↦ (JetBounds.FlatAt.of_germ <|
      eventually_of_mem (s.isOpen_domain.mem_nhds hx.1) (hz i (le_of_not_gt hi))).2
  simpa [mul_assoc] using mul_le_mul_of_nonneg_right ((div_le_iff₀ $ rpow_pos_of_pos (s.epsilon_pos i) β).mp
    (rpow_sub (s.epsilon_pos i) α β ▸ h i hi)) (hf.weight_nonneg i x hx)

theorem congr (he : ∀ n, EqOn (f n) (g n) s.domain) : MemClass s w α g :=
  WeightedJets.congr_on hf (fun _ ↦ s.isOpen_domain) he
end
end MemClass
theorem unweighted_const (c : E) :
    UnweightedClass s 0 fun _ _ ↦ c :=
  index_const (p := 0) (by simp) (norm_nonneg c) (by simp)

theorem bandBound_rpow β :
    BandBound s β (s.epsilon · ^ β) :=
  ⟨1, zero_le_one, 0, fun n ↦ by simp [abs_of_pos $ rpow_pos_of_pos (s.epsilon_pos n) β]⟩
theorem MeanClass.bilinear {s α β}
    {f} {g : ℕ → D → F}
    (hf : MeanClass s α f) (hg : MeanClass s β g)
    (hz : ∀ x ∈ s.domain, s.zeta x ≤ 1) (L : E →L[ℝ] LinR F G) :
    MeanClass s (α + β) (fun n x ↦ L (f n x) $ g n x) :=
  MemClass.mono_weight (StripData.Jets.bilinear hf hg L) fun _ x hx ↦
    mul_le_of_le_one_right (s.zeta_nonneg x hx) (hz x hx)
section
variable {ι : Type*}
def graphDerivative (M : ι → ℝ) (a : D → ℝ) (e v : D)
    (f : ι → D → E) :=
  fun i x ↦ fderiv ℝ (f i) x e + M i • (a x • fderiv ℝ (f i) x v)

theorem StripData.Jets.graphDerivative {s : StripData D} {band : ι → ℕ}
    {K : ι → Set D} {w : ι → D → ℝ} {α κ : ℝ} {f : ι → D → E}
    (hf : s.Jets band K w α f) (e v : D) {a : D → ℝ} {M : Nseq}
    (ha : s.Jets band K 1 0 fun _ ↦ a)
    (hM : BandBound s (-κ) M) (hk : 0 ≤ κ) :
    s.Jets band K w (α - κ) (graphDerivative (M ∘ band) a e v f) := by
  apply ((hf.directional e).mono_exponent (sub_le_self _ hk)).add
  simpa only [Pi.one_apply, one_mul, zero_add, sub_eq_add_neg, comp_apply] using
    (ha.smul (hf.directional v)).band_smul hM
end
end
end WeightedClasses

namespace WeightedJets
variable {ι : Type*}
  {C : JetContext ι D}

/-- Powers at most one preserve the weight to the same power,
provided the original function stays uniformly above a positive multiple of it. -/
theorem rpow {w f : ι → D → ℝ} (hf : WeightedJets C w 0 f)
    {p c : ℝ} (hp1 : p ≤ 1) (hc : 0 < c)
    (hw : ∀ i x, x ∈ C.carrier i → 0 < w i x)
    (hl : ∀ i x, x ∈ C.carrier i → c * w i x ≤ f i x) :
    WeightedJets C (fun i x ↦ w i x ^ p) 0 (fun i x ↦ f i x ^ p) := by
  have hpos i x hx := (mul_pos hc (hw i x hx)).trans_le (hl i x hx)
  refine ⟨fun i x hx ↦ rpow_nonneg (hf.weight_nonneg i x hx) _,
    fun i x hx ↦ (hf.smoothAt i x hx).rpow_const_of_ne (hpos i x hx).ne', fun m ↦ ?_⟩
  obtain ⟨A, hA, q, hb⟩ := hf.bounds m
  obtain ⟨P, hP0, hP⟩ := JetBounds.finite_prefix_ub
    (fun k ↦ ‖(descPochhammer ℝ k).eval p‖) 0 m
  refine ⟨m.factorial * P * (c⁻¹ * A + 1) ^ (m + 1) * c ^ p, by positivity, q * (m + 1), fun i x hx j hj ↦ ?_⟩
  have hs := hf.smoothAt i x hx
  have ha := hw i x hx
  let κ := c * w i x
  let B := (c⁻¹ * A + 1) * C.growth i x ^ q
  have hk0 : 0 < κ := mul_pos hc ha
  have hg := one_le_pow₀ (n := q) (C.growth_ge_one i x hx)
  have hu : SmAt (κ⁻¹ * f i ·) x := contDiffAt_const.mul hs
  have hjet k (hk : k ≤ m) : ‖jDeriv k (κ⁻¹ * f i ·) x‖ ≤ B := by
    change ‖jDeriv k (κ⁻¹ • f i ·) x‖ ≤ B
    rw [JetBounds.norm_const_smul_jet hs, norm_of_nonneg (inv_pos.2 hk0).le]
    refine (mul_le_mul_of_nonneg_left (by simpa using hb i x hx k hk) (inv_pos.2 hk0).le).trans ?_
    dsimp [κ, B]
    field_simp
    linarith
  have hu1 := (one_le_inv_mul₀ hk0).2 (hl i x hx)
  have he : (f i · ^ p) =ᶠ[𝓝 x] fun y ↦ κ ^ p * (κ⁻¹ * f i y) ^ p := by
    filter_upwards [hs.continuousAt.eventually (lt_mem_nhds (hpos i x hx))] with y hy
    rw [← mul_rpow hk0.le (mul_pos (inv_pos.2 hk0) hy).le, mul_inv_cancel_left₀ hk0.ne']
  simp [(he.iteratedFDeriv ℝ j).eq_of_nhds]
  change ‖jDeriv j (fun y ↦ κ ^ p • (κ⁻¹ * f i y) ^ p) x‖ ≤ _
  rw [JetBounds.norm_const_smul_jet (hu.rpow_const_of_ne (by linarith)), norm_of_nonneg (rpow_nonneg hk0.le _)]
  refine (mul_le_mul_of_nonneg_left (JetBounds.comp_prefix_bound_at hu
    (contDiffAt_rpow_const_of_ne (by linarith)) (A := P * B)
    (by positivity) (by bound) ?_ (fun k _ ↦ hjet k) hj) (by positivity)).trans_eq ?_
  · intro k hk
    rw [jDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      iter_deriv_rpow_const, norm_mul, norm_of_nonneg (rpow_nonneg (by linarith) _)]
    gcongr
    · exact hP k hk
    exact (rpow_le_rpow_of_exponent_le hu1 (by linarith : p - k ≤ 1)).trans
      ((le_abs_self _).trans (by simpa using hjet 0 m.zero_le))
  simp [B, κ, mul_rpow hc.le ha.le, mul_pow]
  ring

theorem inv {f} (hf : WeightedJets C 1 0 f)
    {b : ℝ} (hb : 0 < b) (hl : ∀ i x, x ∈ C.carrier i → b ≤ |f i x|) :
    WeightedJets C 1 0 (fun i x ↦ (f i x)⁻¹) := by
  refine (hf.mul_unit (by
    change WeightedJets C (fun _ _ ↦ 1) 0 _
    simpa only [Pi.one_apply, rpow_neg_one, inv_one] using (hf.mul_unit hf).rpow (p := -1)
      (by norm_num) (sq_pos_of_pos hb) (fun _ _ _ ↦ zero_lt_one)
      (fun i x hx ↦ by simpa [sq_abs, pow_two] using pow_le_pow_left₀ hb.le (hl i x hx) 2))).congr_values fun i y ↦ ?_
  grind

open scoped InnerProductSpace in
section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : ι → D → H} (hf : WeightedJets C 1 0 f)
include hf
theorem norm_sq 
    :
    WeightedJets C 1 0 (fun i x ↦ ‖f i x‖ ^ 2) := (hf.bilinear_unit hf (innerSL ℝ)).congr_values fun i y ↦ real_inner_self_eq_norm_sq (f i y)

theorem inv_norm_sq 
    {b : ℝ} (hb : 0 < b) (hl : ∀ i x, x ∈ C.carrier i → b ≤ ‖f i x‖) :
    WeightedJets C 1 0 (fun i x ↦ (‖f i x‖ ^ 2)⁻¹) :=
  hf.norm_sq.inv (sq_pos_of_pos hb) fun i x hx ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    bound
end

/-- The inverse square root of a positive denominator uses half of the
numerator's weight. The band loss of the numerator is preserved. -/
theorem div_sqrt {w f g : ι → D → ℝ} {loss : Nseq}
    (hf : WeightedJets C w loss f) (hg : WeightedJets C w 0 g)
    {c : ℝ} (hc : 0 < c) (hw : ∀ i x, x ∈ C.carrier i → 0 < w i x)
    (hl : ∀ i x, x ∈ C.carrier i → c * w i x ≤ g i x) :
    WeightedJets C (fun i x ↦ sqrt (w i x)) loss
      (fun i x ↦ f i x / sqrt (g i x)) := by
  have h := hf.bilinear (hg.rpow (p := -(1 / 2)) (by norm_num) hc hw hl) (mul ℝ ℝ)
  simp at h
  refine (h.mono_weight fun i x hx ↦ le_of_eq ?_).congr_germ fun i x hx ↦ ?_
  · rw [sqrt_eq_rpow, mul_comm, ← rpow_add_one (hw i x hx).ne']
    norm_num
  filter_upwards [(hg.smoothAt i x hx).continuousAt.eventually
    (lt_mem_nhds ((mul_pos hc (hw i x hx)).trans_le (hl i x hx)))] with y hy
  simp [div_eq_mul_inv, sqrt_eq_rpow, rpow_neg hy.le]

end WeightedJets

-- === NavierStokes.WeightedRadialPrimitive ===
namespace WeightedRadialPrimitive
open FlatPrimitive WeightedClasses ParametricFlatFactor RadialSplit intervalIntegral JetBounds WeightedJets UniformlyBoundedJets
variable {a b c : ℝ}
def delta (L x : ℝ) := min 1 $ min x $ L - x
def zeta cL cR L x := edge cL x * edge cR (L - x)
def weight cL cR L m x := zeta cL cR L x / delta L x ^ m
theorem delta_le_one L x : delta L x ≤ 1 := min_le_left _ _
section
variable (cL cR : ℝ) {L x : ℝ} (hx : x ∈ Ioo 0 L)
include hx
theorem delta_pos : 0 < delta L x := by grind [delta]
theorem zeta_pos : 0 < zeta cL cR L x :=
  mul_pos (edge_pos cL hx.1) $ edge_pos cR $ by grind
end
theorem weight_pos cL cR m {L x} (hx : x ∈ Ioo 0 L) :
    0 < weight cL cR L m x := div_pos (zeta_pos cL cR hx) $ pow_pos (delta_pos hx) m
theorem edge_le_one (hc : 0 ≤ c) x : edge c x ≤ 1 := by
  unfold edge
  split_ifs
  all_goals simp [neg_div]
  positivity
theorem weight_le_left_majorant (hcR : 0 < cR) (hx : 0 < x) (hxL : x ≤ L / 2) :
    weight cL cR L m x ≤ (1 + L) ^ m * (edge cL x / x ^ m) := by
  have := edge_nonneg cL x
  have hL : 0 < 1 + L := by linarith
  have h : x / (1 + L) ≤ delta L x := by
    unfold delta
    simp
    and_intros
    all_goals rw [div_le_iff₀ hL]
    all_goals nlinarith
  have := lt_of_lt_of_le (div_pos hx hL) h
  unfold weight zeta
  grw [edge_le_one hcR.le, ← h, div_pow]
  field_simp
  rfl

theorem weight_reflect :
    weight cL cR L m (L - x) = weight cR cL L m x := by
  unfold weight zeta delta
  grind
section
variable {cL cR L ρ : ℝ} (hcL : 0 < cL) (hcR : 0 < cR)
include hcL hcR
theorem weight_uniform_bound L m :
    ∃ D, 0 ≤ D ∧ ∀ x ∈ Ioo 0 L, weight cL cR L m x ≤ D := by
  choose D hD using isCompact_Icc.exists_bound_of_continuousOn ((@edge_div_pow_contDiff 0 _ hcL m).continuous.max $ (@edge_div_pow_contDiff 0 _ hcR m).continuous.comp $ continuous_sub_left L).continuousOn
  use (1 + L) ^ m * D ⊔ 0, le_max_right ..
  intro x hx
  apply le_max_of_le_left
  have := hD x $ Ioo_subset_Icc_self hx
  simp at this
  have : 0 < 1 + L := by grind
  by_cases h : x ≤ L / 2
  grw [weight_le_left_majorant hcR hx.1 h]
  swap
  rw [← weight_reflect]
  grw [weight_le_left_majorant hcL]
  any_goals gcongr
  all_goals grind
end
theorem edge_rpow {x} (hx : 0 < x) a c :
    edge a x ^ c = edge (c * a) x := by
  rw [edge_of_pos a hx, edge_of_pos (c * a) hx,
    ← exp_mul]
  field_simp
theorem zeta_rpow {L x} (hx : x ∈ Ioo 0 L) cL cR c :
    zeta cL cR L x ^ c = zeta (c * cL) (c * cR) L x := by
  rw [zeta, mul_rpow (edge_nonneg _ _)
    $ edge_nonneg _ _, edge_rpow hx.1,
    edge_rpow $ sub_pos.mpr hx.2, zeta]

/-- Strip weights absorb the inverse edge distances. The remaining scale and
growth can be read in any band chart, extending by flatness at the strip edges. -/
theorem flat_band_jets {ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : StripData D} {band K w α}
    {f : ι → D → E} (hf : s.Jets band K w α f)
    {N U q L gain} (ξ : D → ℝ) {cL cR c d : ℝ}
    (hcL : 0 < cL) (hcR : 0 < cR) (hc : 0 < c)
    (hxi : ∀ x ∈ s.domain, ξ x ∈ Ioo 0 d ∧ s.delta x = delta d (ξ x))
    (hw : ∀ i x, x ∈ s.domain → w i x ≤ zeta cL cR d (ξ x) ^ c)
    (hcover : ∀ i x, x ∈ U → N ≤ band i → x ∈ s.domain ∩ K i ∨
      FlatAt (f i) x)
    (hq : ∀ n, 0 < q n)
    (hs : ∀ m n, N ≤ n → s.epsilon n ^ α ≤ q n ^ gain m)
    (hg : ∀ n ≥ N, s.slow n ≤ L n) :
    ((JetContext.band N (fun _ ↦ U) q L hq fun n hn ↦ (s.one_le_slow n).trans $ hg n hn).reindex band).GainJets gain f := by
  refine reweight_flat hf (fun _ _ _ ↦ zero_le_one)
    (And.elim $ hcover · ·) ?_
  intro m p
  choose W hW hb using weight_uniform_bound (mul_pos hc hcL) (mul_pos hc hcR) d p
  use W, hW, p
  intro i x hx hx'
  choose hy hd using hxi x hx'.1
  have hslow := s.one_le_slow $ band i
  simp [JetContext.factor, JetContext.reindex, StripData.growth, hd, mul_pow, mul_assoc, mul_comm W]
  have := weight_nonneg hf i x hx'
  have := hg _ hx.2
  have := hslow.trans this
  have := hq $ band i
  have := hs m _ hx.2
  gcongr
  grw [hw i x hx'.1]
  simpa [one_le_inv₀, delta_pos hy, delta_le_one, zeta_rpow hy, weight, div_eq_mul_inv, mul_comm] using hb _ hy

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
theorem left_primitive_uniform {cL cR L : ℝ} (hcL : 0 < cL) (hcR : 0 < cR) (hL : 0 < L) (m : ℕ)
 :
    ∃ K, 0 ≤ K ∧ ∀ (f : ℝ → V) A, 0 ≤ A →
      (∀ s ∈ Ioo 0 L, ‖f s‖ ≤ A * weight cL cR L m s) →
      ∀ x, 0 < x → x ≤ L / 2 →
        ‖intervalIntegral f 0 x volume‖ ≤ K * A * weight cL cR L m x := by
  choose C hC using isCompact_Icc.exists_bound_of_continuousOn ((factor_contDiff hcL m contDiff_const).comp $ contDiff_prodMk_right ()).continuous.continuousOn
  have hw := edge_pos cR $ half_pos hL
  use (1 + L) ^ m * L ^ 3 * abs C / edge cR (L / 2), by positivity
  intro f A hA hf x hx hxL
  have := edge_nonneg cL x
  have := @delta_pos L _ ⟨hx, by linarith⟩
  calc
    _ ≤ ∫ s in 0..x, A * (1 + L) ^ m * (edge cL s / s ^ m) :=
      norm_integral_le_of_norm_le hx.le (ae_of_all _ fun s hs ↦ by
        grw [hf s, weight_le_left_majorant hcR hs.1, mul_assoc]
        all_goals grind) $ (continuous_const.mul (@edge_div_pow_contDiff 0 _ hcL m).continuous).intervalIntegrable _ _
    _ ≤ A * (1 + L) ^ m * (abs C * (edge cR (L - x) * (edge cL x / delta L x ^ m) / edge cR _ * L ^ 3)) := by
      have hp := primitive_eq_scale_mul_factor cL m (fun _ ↦ 1) ((), x)
      unfold ParametricFlatFactor.primitive FlatPrimitive.primitive integrand scale at hp
      simp at hp
      have := edge_nonneg cR $ L - x
      rw [intervalIntegral.integral_const_mul, hp, mul_comm _ $ factor ..]
      gcongr _ * (?_ * (?_ * ?_))
      exact le_trans (le_abs_self _) $ le_trans (hC x ⟨hx.le, hxL⟩) $ le_abs_self _
      rw [le_div_iff₀ hw, mul_comm, edge_of_pos cR, edge_of_pos cR, neg_div, neg_div]
      gcongr
      linarith
      unfold delta
      all_goals first | linarith | bound
    _ = _ := by
      unfold weight zeta
      ring
def logLength a b := log $ b / a
def logPosition a X := log $ X / a
def logWeight cL cR a b m X :=
  weight cL cR (logLength a b) m $ logPosition a X
def expCoordinate a s := a * exp s
section
variable {X d : ℝ} (ha : 0 < a)
include ha
theorem logLength_pos (hab : a < b) : 0 < logLength a b :=
  log_pos $ (one_lt_div ha).mpr hab
theorem logPosition_mem (hX : X ∈ Ioo a b) :
    logPosition a X ∈ Ioo 0 (logLength a b) := ⟨log_pos $ (one_lt_div ha).mpr hX.1,
    log_lt_log (div_pos (by grind) ha) $ div_lt_div_of_pos_right hX.2 ha⟩
theorem expCoordinate_logPosition (hX : 0 < X) :
    expCoordinate a (logPosition a X) = X := by
  unfold expCoordinate logPosition
  rw [exp_log]
  field_simp
  positivity
end
def expPullback a (f : ℝ → V) s :=
  expCoordinate a s • f (expCoordinate a s)
variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RadialSplit X E]
theorem radial_jets {ι} {C : JetContext ι X} {a b} {g : Rfn}
    (hr : ∀ i x, x ∈ C.carrier i → radius x ∈ Icc a b) (hg : Sm g) :
    WeightedJets C (fun _ _ ↦ 1) 0 fun _ x ↦ g $ radius x :=
  (UniformlyBoundedJets.of_compact isOpen_univ (fun _ ↦ hg.contDiffOn)
    isCompact_Icc (subset_univ _)).pull (fun _ ↦ ()) radiusLinear hr

theorem radial_unweighted {s : StripData X} {a b} {g : Rfn}
    (hr : ∀ x ∈ s.domain, radius x ∈ Icc a b) (hg : Sm g) :
    UnweightedClass s 0 fun _ x ↦ g $ radius x := by
  simpa [UnweightedClass, MemClass, StripData.Jets, Pi.zero_def] using
    radial_jets (fun _ x hx ↦ hr x hx.1) hg

def logStripData {a : ℝ} (b : ℝ) {cL cR : ℝ} (ha : 0 < a)
    (hcL : 0 < cL) (hcR : 0 < cR) {ε S : Nseq}
    (scaleBounds : JetScaleBounds ε S) :
    StripData X :=
  ⟨radius ⁻¹' Ioo a b, isOpen_Ioo.preimage continuous_radius, ε, S, scaleBounds, fun z ↦ delta (logLength a b) $ logPosition a $ radius z, fun _ hz ↦ delta_pos $ logPosition_mem ha hz, fun z ↦ zeta cL cR (logLength a b) $ logPosition a $ radius z, by
    have := @edge_contDiff ⊤ _ hcL
    have := @edge_contDiff ⊤ _ hcR
    unfold SmOn zeta logPosition
    fun_prop (disch := grind), fun _ hz ↦ le_of_lt $ zeta_pos cL cR $ logPosition_mem ha hz⟩
end WeightedRadialPrimitive
