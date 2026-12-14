import PDE.Evolution.AxisymmetricResidual
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Linear ODEs with parameters

Solution operators for linear Volterra/ODE systems on `C([a,b], E)` via Neumann series, smooth
dependence on parameters, joint smoothness in parameter and time, and weighted polynomial jet
bounds by energy/Grönwall estimates.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped ContDiff Topology InnerProductSpace
open Filter Function MeasureTheory Set LinearMap PiLp Real
attribute [local simp] norm_smul real_inner_smul_left inner_add_right inner_sub_right real_inner_smul_right
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℝ
abbrev Vec2 := Fin 2 → ℝ
abbrev E2 := EuclideanSpace ℝ $ Fin 2
-- === NavierStokes.ParametricODE ===
namespace ParametricODE
open ContinuousLinearMap (id compL opNorm_le_bound)
open intervalIntegral ContinuousMap
open scoped Nat Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
section
variable (a b : ℝ) (E : Type*)
abbrev Curve [TopologicalSpace E] := C(Icc a b, E)
abbrev Coefficient [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Curve a b $ LinR E E
end
variable {a b : ℝ} (hab : a ≤ b) (f : Curve a b E)
def extend t := f $ projIcc a b hab t
theorem continuous_extend : Continuous $ extend hab f :=
  f.continuous.comp continuous_projIcc
theorem extend_coe (t : Icc a b) : extend hab f t = f t := by
  unfold extend
  simp
def integrator : Curve a b E →L[ℝ] Curve a b E :=
  mkContinuous ⟨⟨fun f ↦ ⟨fun t ↦ ∫ s in a..t, extend hab f s, (continuous_primitive (fun _ _ ↦ (continuous_extend hab f).intervalIntegrable _ _) a).comp continuous_subtype_val⟩, by
    intros
    ext
    apply intervalIntegral.integral_add
    all_goals
      apply Continuous.intervalIntegrable
      apply continuous_extend⟩, by
    intros
    ext
    exact integral_smul _ _⟩ (b - a) fun f ↦ (norm_le _ $ by nlinarith [norm_nonneg f]).mpr fun t ↦ (norm_integral_le_of_norm_le_const fun s _ ↦ norm_coe_le_norm f _).trans $ by
    rw [mul_comm]
    gcongr
    grind
variable (A : Coefficient a b E)
def applyCoefficient (u : Curve a b E) : Curve a b E :=
  ⟨fun t ↦ A t $ u t, by fun_prop⟩
def coefficientLinear : Coefficient a b E →ₗ[ℝ] Curve a b E →ₗ[ℝ] Curve a b E where
  toFun A := ⟨⟨applyCoefficient A, by
    intros
    ext
    simp [applyCoefficient]⟩, by
    intros
    ext
    simp [applyCoefficient]⟩
  map_add' := by aesop
  map_smul' := by aesop
def coefficientAction :=
  coefficientLinear.mkContinuous₂
    (𝕜 := ℝ) (𝕜₂ := ℝ) (𝕜₃ := ℝ) 1
    $ fun (A : Coefficient a b E) u ↦ by
      simpa using (norm_le (coefficientLinear A u) $ by positivity).mpr fun t ↦ (A t).le_of_opNorm_le_of_le (norm_coe_le_norm A t) $ norm_coe_le_norm u t
def volterra :=
  ((compL ℝ (Curve a b E) (Curve a b E) $ Curve a b E)
    $ integrator hab).comp $ coefficientAction
def equationOperator :=
  id ℝ (Curve a b E) - volterra hab A
theorem equationOperator_isInvertible :
    (equationOperator hab A).IsInvertible := by
  have hpow n u t :
      ‖(volterra hab A ^ n) u t‖ ≤ (norm A * |t.1 - a|) ^ n / n ! * norm u := by
    induction n generalizing t
    simpa using norm_coe_le_norm u t
    rename_i n ih
    rw [pow_succ']
    change ‖∫ s in a..t.1, _‖ ≤ _
    rw [norm_integral_eq_norm_integral_uIoc]
    apply le_of_le_of_eq (b := ∫ s in Ι a t.1, norm A ^ (n + 1) / n ! * norm u * |s - a| ^ n)
    refine norm_integral_le_of_norm_le (Continuous.integrableOn_uIoc $ by fun_prop)
      $ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
    rcases uIcc_subset_Icc ⟨le_rfl, hab⟩ t.2 $ Ioc_subset_Icc_self hs with hscc
    rw [extend, projIcc_of_mem hab hscc]
    exact le_of_le_of_eq ((A ⟨s, hscc⟩).le_of_opNorm_le_of_le (norm_coe_le_norm A _) $ ih ⟨s, hscc⟩) $ by ring
    rw [MeasureTheory.integral_const_mul, integral_pow_abs_sub_uIoc, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have hs : Summable fun n ↦ volterra hab A ^ n := .of_norm_bounded (summable_pow_div_factorial $ norm A * (b - a)) fun n ↦ opNorm_le_bound _ (by positivity) fun u ↦
    (norm_le _ $ by positivity).mpr (hpow n u · |>.trans $ by
      gcongr
      grind)
  exact .of_inverse hs.one_sub_mul_tsum_pow hs.tsum_pow_mul_one_sub
def resolvent :=
  (equationOperator hab A).inverse
def constantCurve : E →L[ℝ] Curve a b E :=
  mkContinuous ⟨⟨const $ Icc a b, by aesop⟩, by aesop⟩ 1 fun x ↦ (norm_le _ $ by positivity).mpr fun _ ↦ (one_mul _).symm.le
variable (x0q : E) (f : Curve a b E)
def source :=
  constantCurve x0q + integrator hab f
def solution :=
  resolvent hab A $ source hab x0q f
theorem solution_integralEquation B :
    equationOperator hab B (solution hab A x0q f) = constantCurve x0q +
      integrator hab (coefficientAction (A - B) (solution hab A x0q f) + f) := by
  have := (equationOperator_isInvertible hab A).self_apply_inverse $ source hab x0q f
  simp [equationOperator, volterra, source, solution, resolvent] at this ⊢
  linear_combination (norm := abel) this
theorem solutionExtension : ∃ y, y a = x0q ∧ ∀ t : Icc a b, y t = solution hab A x0q f t ∧ HasDerivAt y (A t (y t) + f t) t := by
  let y t := x0q + ∫ s in a..t, extend hab (applyCoefficient A (solution hab A x0q f) + f) s
  have h (t : Icc a b) : y t = solution hab A x0q f t := (congrArg (· t) $ show solution hab A x0q f = constantCurve x0q + integrator hab (applyCoefficient A (solution hab A x0q f) + f) by
    rw [map_add]
    exact (sub_eq_iff_eq_add.1 $ (equationOperator_isInvertible hab A).self_apply_inverse _).trans $ by
      unfold source
      abel).symm
  use y, by simp [y]
  intro t
  use h t
  rcases ((continuous_extend hab _).integral_hasStrictDerivAt a t).hasDerivAt.const_add x0q with hd
  rw [extend_coe] at hd
  rwa [h]
end ParametricODE
-- === NavierStokes.SmoothPathFamily ===
namespace SmoothPathFamily
open ContinuousMap ParametricODE CompactSmoothFamily
variable {P E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {U} (F : P × ℝ → E)
abbrev pathFamily p := family (Icc a b) F p
variable [NormedAddCommGroup P] [NormedSpace ℝ P]
theorem iteratedFDeriv_pathFamily_apply U V
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (F : P × ℝ → E) (hF : SmOn F $ U ×ˢ V)
    {p} (hp : p ∈ U) k (v : Fin k → P) (t : Icc a b) :
    jDeriv k (pathFamily F) p v t =
      jDeriv k (fun q ↦ F (q, t)) p v := by
  simpa [iteratedFDerivWithin_of_isOpen k hU hp] using congrArg (· v) $ ((evalCLM ℝ t).iteratedFDerivWithin_comp_left (contDiffOn_family_of_joint hU hV hI hF p hp) hU.uniqueDiffOn hp $ nat_le_infty k).symm.trans $ iteratedFDerivWithin_congr (fun q hq ↦ family_apply_of_joint hI hF.continuousOn hq t) hp k
variable [CompleteSpace E] (hab : a ≤ b)
def odeFamily (A : P × ℝ → LinR E E) (x0q : P → E)
    (f : P × ℝ → E) (p : P) : C(Icc a b, E) :=
  solution hab (pathFamily A p) (x0q p) $ pathFamily f p
theorem contDiffOn_odeFamily_of_joint {A : P × ℝ → LinR E E} :
    SmOn (family (Icc a b) A) U → SmOn x0q U → SmOn (family (Icc a b) f) U →
    SmOn (odeFamily hab A x0q f) U := by
  intros
  have : Sm (resolvent (E := E) hab) := contDiff_iff_contDiffAt.2 fun A ↦ (equationOperator_isInvertible hab A).contDiffAt_map_inverse.comp A $ by
    unfold equationOperator
    fun_prop
  unfold Sm SmOn odeFamily solution source at *
  fun_prop
end SmoothPathFamily
-- === NavierStokes.JointODE ===
open ParametricODE SmoothPathFamily CompactSmoothFamily
namespace JointODE
variable {P E : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ}
  {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set P}
section
variable (a : ℝ)
def affineTime t s := a + s * (t - a)
variable (F : P × ℝ → W) (w : (P × ℝ) × ℝ)
def timeMap :=
  (w.1.1, affineTime a w.1.2 w.2)
theorem contDiff_timeMap : Sm $ timeMap (P := P) a := by
  unfold Sm timeMap affineTime
  fun_prop
def rescale :=
  (w.1.2 - a) • F (timeMap a w)
def reparamSolution A (x0q : P → E) f z :=
  odeFamily zero_le_one
    (rescale a A) (x0q ·.1) (rescale a f) z ⟨1, zero_le_one, le_rfl⟩
end
attribute [local simp] affineTime rescale timeMap
theorem affineTime_mem (ht : t ∈ Icc a b) (hs : s ∈ Icc 0 1) :
    affineTime a t s ∈ Icc a b := by
  unfold affineTime
  cases ht
  cases hs
  constructor
  all_goals nlinarith
theorem rescale_contDiffOn
    (F : P × ℝ → W)
    (hF : SmOn F $ U ×ˢ V)
    (hmap : MapsTo (timeMap a) (Q ×ˢ S) $ U ×ˢ V) :
    SmOn (rescale a F) $ Q ×ˢ S :=
  ContDiffOn.smul (by fun_prop) $ hF.comp (contDiff_timeMap a).contDiffOn hmap
theorem reparamSolution_contDiffAt U V
    (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (A : P × ℝ → LinR E E) x0q f
    (hA : SmOn A $ U ×ˢ V) (hx0 : SmOn x0q U)
    (hf : SmOn f $ U ×ˢ V) {z} (hz : z ∈ U ×ˢ Icc a b) :
    SmAt (reparamSolution a A x0q f) z := by
  choose Q S hQ hS hzQ hIS hQS using generalized_tube_lemma isCompact_singleton isCompact_Icc ((hU.prod hV).preimage (contDiff_timeMap a).continuous) (by
        rintro ⟨q, s⟩ ⟨rfl, hs⟩
        use hz.1, hI $ affineTime_mem hz.2 hs)
  exact ((ContinuousMap.evalCLM ℝ _).contDiff.comp_contDiffOn (contDiffOn_odeFamily_of_joint zero_le_one (contDiffOn_family_of_joint hQ hS hIS $ rescale_contDiffOn A hA hQS) (hx0.comp contDiffOn_fst fun q hq ↦ (hQS $ mk_mem_prod hq $ hIS ⟨le_rfl, zero_le_one⟩).1) $ contDiffOn_family_of_joint hQ hS hIS $ rescale_contDiffOn f hf hQS) z $ hzQ rfl).contDiffAt_open hQ $ hzQ rfl
omit [NormedSpace ℝ P]
theorem reparamSolution_hasDerivWithinAt (hab : a ≤ b) {A : _ → LinR E E} x0q f : ContinuousOn A (U ×ˢ Icc a b) → ContinuousOn f (U ×ˢ Icc a b) → p ∈ U →
    ∀ y, y = reparamSolution a A x0q f ∘ (p, ·) → y a = x0q p ∧ ∀ t ∈ Icc a b, HasDerivWithinAt y (A (p,t) (y t) + f (p,t)) (Icc a b) t := by
  intro hA hf hp y hy
  choose u hu0 _ hu1 using solutionExtension hab (pathFamily A p) (x0q p) $ pathFamily f p
  simp only [family_apply, slice_continuous hA hp, slice_continuous hf hp] at hu1
  have he t : t ∈ Icc a b → y t = u t := by
    intro ht
    choose y hy0 hy1 hy2 using solutionExtension zero_le_one (pathFamily (rescale a A) (p, t)) _ $ pathFamily (rescale a f) (p, t)
    choose hB h using show ContinuousOn (fun s ↦ rescale a A ((p, t), s)) (Icc 0 1) ∧ ContinuousOn (fun s ↦ rescale a f ((p, t), s)) (Icc 0 1) by
      unfold rescale timeMap affineTime
      constructor
      all_goals fun_prop (disch := exact fun s hs ↦ ⟨hp, affineTime_mem ht hs⟩)
    simp only [family_apply hB.domRestrict, family_apply h.domRestrict, Subtype.forall] at hy1 hy2
    have hd s (hs : s ∈ Icc 0 1) : HasDerivAt (y - u ∘ affineTime a t) (rescale a A ((p, t), s) ((y - u ∘ affineTime a t) s)) s := by
      convert (hy2 s hs).sub ((hu1 ⟨_, affineTime_mem ht hs⟩).scomp s $ ((hasDerivAt_id s).mul_const _).const_add a) using 1
      rfl
      simp
      module
    choose C hC using isCompact_Icc.exists_bound_of_continuousOn hB
    exact (congrFun hy t).trans $ (hy1 1 $ by simp).symm.trans $ (sub_eq_zero.1 $ eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (HasDerivAt.continuousOn hd) (fun s hs ↦ (hd s $ Ico_subset_Icc_self hs).hasDerivWithinAt) (by simp_all) (fun s hs ↦ ContinuousLinearMap.le_of_opNorm_le _ (hC s $ Ico_subset_Icc_self hs) _) 1 $ by simp).trans $ by simp
  use (he a ⟨le_rfl, hab⟩).trans hu0, fun t ht ↦ he t ht ▸ (hu1 ⟨t, ht⟩).hasDerivWithinAt.congr_of_mem he ht
variable {P Q E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem pathFamily_smul (G : Q × ℝ → E) q (c : ℝ) {p : P} (h : ∀ t : Icc a b, F (p, t) = c • G (q, t)) :
    pathFamily (a := a) (b := b) F p = c • pathFamily G q := by
  unfold pathFamily family
  rw [funext h]
  by_cases c = 0
  all_goals aesop (add simp continuous_const_smul_iff₀)

/-- Rescaling the clock preserves the normalized coefficient path and scales the zero-initial-data solve. -/
theorem reparam_zero_clock_smul
    {A B} {f : P × ℝ → E} {g} {z : P × ℝ} {w : Q × ℝ} r c
    (ht : r * z.2 = w.2)
    (hA : ∀ s : Icc 0 1, A (z.1, s.1 * z.2) = r • B (w.1, r * (s.1 * z.2)))
    (hf : ∀ s : Icc 0 1, f (z.1, s.1 * z.2) = (r * c) • g (w.1, r * (s.1 * z.2))) :
    reparamSolution 0 A 0 f z = c • reparamSolution 0 B 0 g w := by
  unfold reparamSolution odeFamily
  rw [pathFamily_smul (rescale 0 B) w 1, pathFamily_smul (rescale 0 g) w c]
  unfold solution source
  simp
  all_goals
    intro s
    simp [hA s, hf s, smul_smul, ← ht]
    ring_nf
end JointODE
-- === NavierStokes.WeightedODEJets ===
namespace WeightedODEJets
open Finset (mem_range sum_le_sum sum_mul)
open ContinuousMap ContinuousMultilinearMap
variable {Q H : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {a b : ℝ}
theorem norm_iteratedFDeriv_odeFamily_le_polynomial (hab : a ≤ b)
    U V (hU : IsOpen U) (hV : IsOpen V) (hI : Icc a b ⊆ V)
    (A : Q × ℝ → LinR H H) x0q f
    (hA : SmOn A $ U ×ˢ V) (hx0 : SmOn x0q U)
    (hf : SmOn f $ U ×ˢ V) {p} (hp : p ∈ U)
    (rate W : Rfn) {μ S K w} (hmu : 0 ≤ μ)
    (hW : ∀ t, 0 < W t) (hdW : ∀ t, HasDerivAt W (rate t * W t) t)
    (henergy : ∀ t : Icc a b, ∀ x, inner ℝ x (A (p, t) x) ≤ (rate t + μ) * norm x ^ 2)
    (hC : exp (μ * (b - a)) ≤ K) (hS : 1 ≤ S) (hK : 1 ≤ K) (hw : 0 ≤ w)
    (hslot : b - a ≤ K * S) m N
    (hAj : ∀ j ≤ N, ∀ t : Icc a b,
      ‖jDeriv j (fun q ↦ A (q, t)) p‖ ≤ K * S ^ m)
    (hxj : ∀ j ≤ N, ‖jDeriv j x0q p‖ ≤ w * K * S ^ m * W a)
    (hfj : ∀ j ≤ N, ∀ t : Icc a b,
      ‖jDeriv j (fun q ↦ f (q, t)) p‖ ≤ w * K * S ^ m * W t)
    n (hn : n ≤ N) t :
    ‖jDeriv n (odeFamily hab A x0q f · t) p‖ ≤
      w * (2 ^ (N + 1) * K ^ 3) ^ (n + 1) * S ^ ((m + 1) * (n + 1)) * W t := by
  let u := odeFamily hab A x0q f
  rcases contDiffOn_family_of_joint hU hV hI hf with hfp
  rcases contDiffOn_odeFamily_of_joint hab (contDiffOn_family_of_joint hU hV hI hA) hx0 hfp with hu
  rcases hU.mem_nhds hp with hp_nhds
  let X := w * K * S ^ m
  let Ap : Coefficient a b H := pathFamily A p
  have env x0 (g : Curve a b H) X F (hg : ∀ t, ‖g t‖ ≤ F * W t) t : 0 ≤ X → 0 ≤ F → norm x0 ≤ X * W a →
      ‖solution hab Ap x0 g t‖ ≤ (X + F * (b - a)) * K * W t := by
    intro _ hF hx0
    choose y hy0 hy hy' using solutionExtension hab Ap x0 g
    let E s := (exp (μ * (s - a)) * W s)⁻¹
    have hEp s : 0 < E s := by
      have := hW s
      positivity
    have hE s : HasDerivAt E (-(μ + rate s) * E s) s := by
      convert! ((((hasDerivAt_id s).sub_const a).const_mul μ).exp.mul $ hdW s).inv (inv_pos.1 $ hEp s).ne' using 1
      simp [E]
      field_simp
    have h := le_gronwallBound_of_liminf_deriv_right_le (ε := F)
      (fun s hs ↦ ((hE s).smul $ hy' ⟨s, hs⟩).continuousAt.norm.continuousWithinAt) (fun s hs r hr ↦ ?_)
      (by simpa [E, hy0, abs_of_pos $ hW a, inv_mul_le_iff₀ $ hW a, mul_comm] using hx0)
      (fun _ _ ↦ le_add_of_nonneg_left (zero_mul _).ge) t t.2
    rw [gronwallBound_K0, Pi.smul_apply', norm_smul, norm_of_nonneg (hEp t).le, ← le_div_iff₀' $ hEp t, div_inv_eq_mul, hy t] at h
    beta_reduce at h
    have := hW t
    have := t.2.2
    apply le_trans h
    rw [mul_assoc]
    gcongr
    exact le_trans (exp_le_exp.2 $ by gcongr) hC
    rcases Ico_subset_Icc_self hs with hs'
    rcases (hE s).smul $ hy' ⟨s, hs'⟩ with hv
    have := hEp s
    have hgE : E s * ‖g ⟨s, hs'⟩‖ ≤ F := by
      rw [inv_mul_le_iff₀ $ inv_pos.1 this]
      nlinarith only [hg ⟨s, hs'⟩, one_le_exp $ mul_nonneg hmu $ sub_nonneg.2 hs.1, mul_nonneg hF (hW s).le]
    by_cases h0 : y s = 0
    apply hv.hasDerivWithinAt.liminf_right_slope_norm_le
    simpa [h0, abs_of_pos this] using lt_of_le_of_lt hgE hr
    rcases smul_ne_zero this.ne' h0 with h1
    apply HasDerivWithinAt.liminf_right_slope_le $ by simpa [-norm_smul, mul_div_mul_left _ _ $ two_ne_zero' ℝ] using (hv.norm_sq.sqrt $ pow_ne_zero 2 $ norm_ne_zero_iff.2 h1).hasDerivWithinAt
    rw [div_lt_iff₀ $ norm_pos_iff.2 h1]
    simp [abs_of_pos this]
    nlinarith only [mul_le_mul_of_nonneg_left (family_apply_of_joint hI hA.continuousOn hp _ ▸ henergy ⟨s, hs'⟩ (y s)) $ sq_nonneg $ E s, real_inner_le_norm (y s) $ g ⟨s, hs'⟩, sq_nonneg $ E s, hr, mul_pos this $ norm_pos_iff.2 h0, hgE]
  let B0q := (X + X * (b - a)) * K
  let K' := 2 ^ N * (K * S ^ m)
  let Q0 := 1 + K * (b - a) * K'
  have hQ : 1 ≤ Q0 := le_add_of_nonneg_right $ by positivity
  have hstep k : k ≤ N → ∀ s, ‖jDeriv k (u · s) p‖ ≤ B0q * Q0 ^ k * W s := by
    induction k using Nat.strong_induction_on
    rename_i k ih
    intro hkN s
    cases k
    simpa [u, odeFamily] using env _ _ _ _ (fun z ↦ by simpa [family_apply_of_joint hI hf.continuousOn hp] using hfj 0 bot_le z) s (by positivity) (by positivity) $ by simpa using hxj 0 bot_le
    rename_i n'
    let k := n' + 1
    have := hW s
    apply opNorm_le_bound $ by positivity
    intro v
    let P := ∏ i, ‖v i‖
    rcases nat_le_infty k with hk
    have hev (F : Q → Curve a b H) (hF : SmOn F U) z : jDeriv k (F · z) p v = jDeriv k F p v z := congrArg (· v) $ (evalCLM ℝ z).iteratedFDeriv_comp_left (hF.contDiffAt hp_nhds) hk
    let rem q := coefficientAction (pathFamily A q - Ap) $ u q
    have hrem : SmOn rem U := by
      have := contDiffOn_family_of_joint hU hV hI hA
      unfold SmOn at *
      fun_prop
    rcases hx0.contDiffAt hp_nhds with hx
    rcases (hrem.add hfp).contDiffAt hp_nhds with hr
    rw [hev u hu s, show u = (resolvent hab Ap ∘L constantCurve.coprod (integrator hab)) ∘ fun q ↦ (x0q q, rem q + pathFamily f q) from funext fun q ↦ ((equationOperator_isInvertible hab _).inverse_apply_eq.2 (solution_integralEquation hab ..).symm).symm, jDeriv, ContinuousLinearMap.iteratedFDeriv_comp_left _ (hx.prodMk hr) hk, iteratedFDeriv_prodMk hx hr hk]
    apply (env _ _ (X * P) ((X + K' * B0q * Q0 ^ n') * P) ?_ s (by positivity) (by positivity) $ le_trans ((jDeriv k x0q p).le_opNorm v) $ by
      rw [mul_right_comm]
      gcongr
      exact hxj k hkN).trans
    rw [pow_succ, mul_right_comm _ (W s)]
    gcongr ?_ * _
    linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hQ (n := n')) (show 0 ≤ B0q * P by positivity)]
    intro z
    simp [fun_iteratedFDeriv_add_apply ((hrem.contDiffAt hp_nhds).of_le hk) $ (hfp.contDiffAt hp_nhds).of_le hk]
    have hAz : SmOn (fun q ↦ A (q, z)) U := hA.comp (by fun_prop) fun q hq ↦ ⟨hq, hI z.2⟩
    rcases norm_iteratedFDerivWithin_clm_apply (hAz.sub $ contDiffOn_const (c := A (p, z))) ((evalCLM ℝ z).contDiff.comp_contDiffOn hu) hU.uniqueDiffOn hp hk with hclm
    simp only [iteratedFDerivWithin_of_isOpen _ hU hp] at hclm
    have := hW z
    apply le_trans (norm_add_le _ _)
    rw [add_comm X, add_mul, add_mul]
    gcongr
    rw [← hev rem hrem z]
    apply le_trans (le_opNorm _ v)
    rw [mul_right_comm]
    gcongr
    rw [jDeriv, (EventuallyEq.iteratedFDeriv ℝ (eventually_of_mem hp_nhds fun q hq ↦ ?_) k).eq_of_nhds]
    apply le_trans hclm
    refine le_trans (sum_le_sum fun i hi ↦ (?_ : _ ≤ ↑(k.choose i) * (K * S ^ m * (B0q * Q0 ^ n' * W z)))) ?_
    rcases eq_or_ne i 0 with rfl | hi0
    simp
    positivity
    have := mem_range.1 hi
    rw [mul_assoc]
    gcongr
    simpa [fun_iteratedFDeriv_sub_apply ((hAz.contDiffAt hp_nhds).of_le $ nat_le_infty i) contDiffAt_const, iteratedFDeriv_const_of_ne hi0] using hAj i (by omega) z
    apply le_trans (ih _ (by omega) (by omega) z)
    gcongr
    omega
    rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    simp only [K', mul_assoc]
    gcongr
    norm_num
    rw [← family_apply_of_joint hI hA.continuousOn hq, ← family_apply_of_joint hI hA.continuousOn hp]
    rfl
    exact iteratedFDeriv_pathFamily_apply U V hU hV hI f hf hp k v z ▸ le_trans (le_opNorm _ v) $ by rw [mul_right_comm]; gcongr; exact hfj k hkN z
  apply le_trans (hstep n hn t)
  apply mul_le_mul_of_nonneg_right _ (hW t).le
  have hX : 0 ≤ K * X := by positivity
  obtain : 1 ≤ K * K' * K * S
  bound
  rw [pow_mul, mul_assoc w, ← mul_pow, pow_succ' _ n, ← mul_assoc w, pow_succ 2 N, pow_succ S m]
  gcongr ?_ * ?_ ^ _
  linarith [mul_le_mul_of_nonneg_left hslot hX, le_mul_of_one_le_right hX $ one_le_mul_of_one_le_of_one_le hK hS, mul_le_mul_of_nonneg_right (one_le_pow₀ (n := N) one_le_two) $ show 0 ≤ K * X * K * S by positivity]
  linarith [mul_le_mul_of_nonneg_left hslot $ show 0 ≤ K * K' by positivity]
end WeightedODEJets
end NavierStokes
end
