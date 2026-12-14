import PDE.FourierElliptic.HarmonicCalculus

/-!
# Cylindrical curl, vector potentials and chart naturality

Cylindrical curl and vector potentials with div-curl identities, smooth slot cutoffs, weighted
frame families, coefficient transport identities, directional invariance, graph residuals of
pullbacks, polar coordinates, smooth steps with radial primitives, and naturality of scaled
coefficient classes under chart changes.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
open scoped ContDiff Topology ComplexConjugate InnerProductSpace
namespace NavierStokes
open WeightedClasses ProblemStatement RadialPullback

noncomputable section
open Function MeasureTheory Filter HarmonicFields
-- === NavierStokes.CurlClassBounds ===
namespace CurlClassBounds
open Set Complex HarmonicCalculus ContinuousLinearMap Pi Real Fin PhysicalGraphBounds
variable {D F : Type*} {x} {U : Set D} [NormedAddCommGroup F] [NormedSpace ℝ F]
def complexify : LinR Space ComplexVector :=
  pi (ofRealCLM.comp $ EuclideanSpace.proj ·)
@[simp] theorem complexify_apply a i : complexify a i = (a i : ℂ) := rfl
def complexCrossLinear : ComplexVector →L[ℝ] LinR ComplexVector ComplexVector :=
  (proj 1).smulRight
      ((proj 2).smulRight $ single 0 (1 : ℂ)) -
  (proj 2).smulRight
      ((proj 1).smulRight $ single 0 (1 : ℂ)) +
  (proj 2).smulRight
      ((proj 0).smulRight $ single 1 (1 : ℂ)) -
  (proj 0).smulRight
      ((proj 2).smulRight $ single 1 (1 : ℂ)) +
  (proj 0).smulRight
      ((proj 1).smulRight $ single 2 (1 : ℂ)) -
  (proj 1).smulRight
      ((proj 0).smulRight $ single 2 (1 : ℂ))
section
variable (n a)
def normalCross : ComplexVector :=
  complexCrossLinear (complexify n) a
def normalCoefficient : ComplexVector :=
  (‖n‖ ^ 2)⁻¹ • normalCross n a
end
variable [NormedAddCommGroup D] [NormedSpace ℝ D]
def cylindricalCurl {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (R : D → ℝ) (Vr Vth Vz : D → D) (a : D → Fin 3 → V) (x : D) : Fin 3 → V :=
  ![(R x)⁻¹ • along Vth (a · 2) x -
      along Vz (a · 1) x,
    along Vz (a · 0) x -
      along Vr (a · 2) x,
    along Vr (a · 1) x + (R x)⁻¹ • a x 1 -
      (R x)⁻¹ • along Vth (a · 0) x]
def curlRemainder
    (K : ℝ) R Vr Vth Vz (B : D → ComplexVector) x :=
  (1 / K) • (I • cylindricalCurl R Vr Vth Vz B x)
structure GeometryAt (R : D → ℝ) (Vr Vth Vz : D → D) (x : D) : Prop where
  radius_smooth : SmAt R x
  radius_ne : R x ≠ 0
  radial_smooth : SmAt Vr x
  angular_smooth : SmAt Vth x
  axial_smooth : SmAt Vz x
  radial_radius : along Vr R x = 1
  axial_radius : along Vz R x = 0
  radial_angular : rDeriv Vth x (Vr x) = rDeriv Vr x (Vth x)
  radial_axial : rDeriv Vz x (Vr x) = rDeriv Vr x (Vz x)
  angular_axial : rDeriv Vz x (Vth x) = rDeriv Vth x (Vz x)

/-- A linear radius and a radial direction depending only on that radius
give commuting spatial directions when the other two directions are constant. -/
theorem GeometryAt.of_radial_profile (R : LinR D ℝ) {Vr} vth vz {x}
    (hR : R x ≠ 0) (hVr : SmAt Vr (R x))
    (hr : R (Vr (R x)) = 1) (hth0 : R vth = 0) (hz : R vz = 0) :
    GeometryAt R (Vr ∘ R) (fun _ ↦ vth) (fun _ ↦ vz) x := by
  constructor
  all_goals
    unfold SmAt at *
    first | fun_prop | simp_all [along, fderiv_comp x hVr.diffAt]

/-- The cylindrical identities are pointwise; openness is needed only when
upgrading smoothness on a set to smoothness at one of its points. -/
abbrev CylindricalGeometry (U : Set D) R Vr Vth Vz :=
  ∀ x ∈ U, GeometryAt R Vr Vth Vz x
theorem _root_.NavierStokes.SignedWaveUpdate.along_smul V {f : D → ℝ} {g : D → F} {x}
    (hf : DfAt f x) (hg : DfAt g x) :
    along V (fun y ↦ f y • g y) x = along V f x • g x + f x • along V g x := by
  simp [along, fderiv_fun_smul hf hg]
  grind
theorem phaseNormal_contDiffAt {x} {R Φ} {Vr Vth Vz : D → D}
    (hR : SmAt R x) (hRn : R x ≠ 0)
    (hr : SmAt Vr x) (hth : SmAt Vth x) (hz : SmAt Vz x)
    (hPhiq : SmAt Φ x) : SmAt (phaseNormal R Vr Vth Vz Φ) x := by
  apply contDiffAt_piLp'
  intro i
  fin_cases i
  all_goals apply_rules [contDiffAt_along, ContDiffAt.div]
theorem phaseNormal_contDiffOn_of_fields {R Vr Vth Vz Φ}
    (hU : IsOpen U) (hR : SmOn R U) (hne : ∀ x ∈ U, R x ≠ 0)
    (hr : SmOn Vr U) (ht : SmOn Vth U) (hz : SmOn Vz U) (hPhi0 : SmOn Φ U) :
    SmOn (phaseNormal R Vr Vth Vz Φ) U := by
  simp_all [hU.contDiffOn_iff, phaseNormal_contDiffAt]
theorem phaseNormal_contDiffOn {R Vr Vth Vz}
    (G : CylindricalGeometry U R Vr Vth Vz) (hU : IsOpen U) {Φ} (hPhi0 : SmOn Φ U) :
    SmOn (phaseNormal R Vr Vth Vz Φ) U := fun x hx ↦ by
  cases G x hx
  apply ContDiffAt.contDiffWithinAt
  apply phaseNormal_contDiffAt <;> solve_by_elim [hPhi0.contDiffAt_open hU]
theorem normalCoefficient_contDiffAt {x : D} {N : D → Space} {a : D → ComplexVector}
    (hN : SmAt N x) (ha : SmAt a x) (hne : N x ≠ 0) :
    SmAt (fun y ↦ normalCoefficient (N y) (a y)) x :=
  ((hN.norm_sq ℝ).inv $ by simpa).smul $ by
    unfold normalCross
    fun_prop
theorem normalCoefficient_contDiffOn {N a} (hU : IsOpen U)
    (hN : SmOn N U) (ha : SmOn a U) (hne : ∀ x ∈ U, N x ≠ 0) :
    SmOn (fun x ↦ normalCoefficient (N x) (a x)) U := by
  simp_all [hU.contDiffOn_iff, normalCoefficient_contDiffAt]
def coefficient (R : D → ℝ) (Vr Vth Vz : D → D)
    (Φ : D → ℝ) (a : D → ComplexVector) (x : D) : ComplexVector :=
  normalCoefficient (phaseNormal R Vr Vth Vz Φ x) $ a x
def inverseCarrier (K : ℝ) := I / (K : ℂ)
section
variable (K) (R : D → ℝ) (Vr Vth Vz : D → D) (Φ : D → ℝ) (a : D → ComplexVector)
def vectorPotential : D → ComplexVector :=
  vectorMode K Φ (inverseCarrier K • coefficient R Vr Vth Vz Φ a ·)
def realizedCoefficient (x : D) : ComplexVector :=
  a x + curlRemainder K R Vr Vth Vz (coefficient R Vr Vth Vz Φ a) x
end
theorem curlRemainder_contDiffAt (K : ℝ) {R : D → ℝ} {Vr Vth Vz : D → D} {B : D → ComplexVector}
    (hR : SmAt (fun y ↦ (R y)⁻¹) x) (hr : SmAt Vr x) (ht : SmAt Vth x)
    (hz : SmAt Vz x) (hB : SmAt B x) : SmAt (curlRemainder K R Vr Vth Vz B) x := by
  unfold curlRemainder cylindricalCurl along
  simp [contDiffAt_pi, forall_fin_succ, -real_smul]
  and_intros <;> fun_prop
theorem realizedCoefficient_contDiffOn K {R Vr Vth Vz Φ a}
    (hU : IsOpen U) (hR : SmOn (fun x ↦ (R x)⁻¹) U) (hr : SmOn Vr U)
    (ht : SmOn Vth U) (hz : SmOn Vz U) (ha : SmOn a U)
    (hc : SmOn (coefficient R Vr Vth Vz Φ a) U) :
    SmOn (realizedCoefficient K R Vr Vth Vz Φ a) U := by
  simp_all [hU.contDiffOn_iff]
  intro x hx
  apply_rules [ContDiffAt.add, curlRemainder_contDiffAt]
theorem cylindricalCurl_vectorPotential_of_differentiable
    {R} {Vr Vth Vz} {K} (hK : K ≠ 0)
    {Φ} {a} {x : D}
    (hPhiq : DfAt Φ x)
    (hB : ∀ i, DfAt (coefficient R Vr Vth Vz Φ a · i) x)
    (hn : phaseNormal R Vr Vth Vz Φ x ≠ 0)
    (ht : normalDot (phaseNormal R Vr Vth Vz Φ x) (a x) = 0) :
    cylindricalCurl R Vr Vth Vz (vectorPotential K R Vr Vth Vz Φ a) x =
      vectorMode K Φ (realizedCoefficient K R Vr Vth Vz Φ a) x := by
  set e1 := phaseNormal R Vr Vth Vz Φ x
  have hcros : a x = -normalCross e1 (coefficient R Vr Vth Vz Φ a x) := by
    have := congrArg ofReal e1.norm_sq_eq
    ext i
    fin_cases i
    all_goals
      unfold coefficient normalCoefficient normalCross complexCrossLinear normalDot e1 phaseNormal at *
      simp [sum_univ_three] at *
      field_simp [hn]
      grind
  ext i
  unfold vectorMode mode realizedCoefficient
  simp [hcros]
  fin_cases i
  all_goals
    unfold curlRemainder cylindricalCurl vectorPotential vectorMode normalCross complexCrossLinear e1 phaseNormal inverseCarrier
    simp [↓along_mode _ K hPhiq, along_const_mul, hB, mode, phaseFactor]
    grind [I_mul_I, ofReal_eq_zero]
/-- The divergence of a cylindrical curl vanishes at a point of a commuting frame. -/
theorem GeometryAt.div_curl [NormedAddCommGroup A] [NormedSpace ℝ A]
    (G : GeometryAt R Vr Vth Vz x) {B : D → Fin 3 → A}
    (hBi : ∀ i, ContDiffAt ℝ 2 (B · i) x) :
    cylindricalDivergence R Vr Vth Vz (cylindricalCurl R Vr Vth Vz B) x = 0 := by
  cases G
  simp_all (maxDischargeDepth := 4) [cylindricalDivergence, cylindricalCurl, along, fderiv_fun_sub, fderiv_fun_add, fderiv_fun_smul, fderiv_clm_apply, DifferentiableAt.clm_apply, ((hBi _).fderiv_right le_rfl).differentiableAt_one, ContDiffAt.diffAt, fderiv_fun_comp x $ differentiableAt_inv ‹_›, (hBi _).differentiableAt, ((hBi _).isSymmSndFDerivAt _).eq]
  module
theorem realizedCoefficient_divergence_at {K} (hK : K ≠ 0)
    {R} {Vr Vth Vz} {Φ} {a : D → ComplexVector} {x}
    (G : GeometryAt R Vr Vth Vz x) (hPhiq : SmAt Φ x) (ha : SmAt a x)
    (hn : phaseNormal R Vr Vth Vz Φ x ≠ 0)
    (ht : GermEq x (fun y ↦ normalDot (phaseNormal R Vr Vth Vz Φ y) $ a y) fun _ ↦ 0) :
    cylindricalDivergence R Vr Vth Vz
      (vectorMode K Φ $ realizedCoefficient K R Vr Vth Vz Φ a) x = 0 :=
  have hN := phaseNormal_contDiffAt G.radius_smooth G.radius_ne G.radial_smooth G.angular_smooth G.axial_smooth hPhiq
  have := normalCoefficient_contDiffAt hN ha hn
  (divergence_germ _ _ _ _ $ by
      filter_upwards [eventually_differentiableAt hPhiq, eventually_differentiableAt this,
        hN.continuousAt.eventually_ne hn, ht] using fun y h ↦ cylindricalCurl_vectorPotential_of_differentiable hK h ∘ differentiableAt_pi.mp).self_of_nhds ▸ G.div_curl fun i ↦ contDiffAt_infty.mp (by
          have := character_smooth K
          unfold vectorPotential vectorMode mode carrier coefficient
          fun_prop) 2
variable (R : D → ℝ) (Vr Vth Vz : D → D) {V} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem cylindricalCurl_tsupport_subset 
    (B : D → Fin 3 → V) : tsupport (cylindricalCurl R Vr Vth Vz B) ⊆ tsupport B :=
  closure_minimal (support_subset_iff'.2 fun x hn ↦ by
    simp [cylindricalCurl, image_eq_zero_of_notMem_tsupport hn, (along_components_germ (notMem_tsupport_iff_eventuallyEq.mp hn) _).self_of_nhds]
    unfold along
    simp) isClosed_closure
end CurlClassBounds

-- === NavierStokes.GaussianTailFlat ===
namespace GaussianTailFlat
open Set Finset Real
variable {L : ℝ}
def profile : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 5
  rOut := 1 / 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num
theorem profile_contDiff : Sm profile := profile.contDiff
theorem profile_mem_Icc v : profile v ∈ Icc (0 : ℝ) 1 :=
  ⟨profile.nonneg, profile.le_one⟩
variable {v : ℝ}
theorem profile_zero (hv : 1 / 3 ≤ |v - 1 / 2|) : profile v = 0 :=
  profile.zero_of_le_dist hv
theorem profile_eventually_one (hv : |v - 1 / 2| < 1 / 5) :
    GermEq v profile fun _ ↦ 1 :=
  profile.eventuallyEq_one_of_mem_ball hv
theorem profile_eventually_zero (hv : 1 / 3 < |v - 1 / 2|) :
    GermEq v profile fun _ ↦ 0 :=
  notMem_tsupport_iff_eventuallyEq.mp $ profile.tsupport_eq ▸ hv.not_ge
section
variable (L)
def slotCutoff v := profile $ v / L
theorem slotCutoff_contDiff : Sm $ slotCutoff L :=
  profile_contDiff.comp $ contDiff_id.div_const L
end

theorem slotCutoff_supported {L a b} (hL : 0 < L) (ha : a ≤ L / 6) (hb : 5 * L / 6 ≤ b) :
    support (slotCutoff L) ⊆ Icc a b := by
  intro t ht
  have h : |t / L - 1 / 2| < 1 / 3 := lt_of_not_ge fun h ↦ ht $ profile_zero h
  apply Icc_subset_Icc ha hb
  constructor <;> nlinarith [abs_lt.mp h, div_mul_cancel₀ t hL.ne']
end GaussianTailFlat
-- === NavierStokes.WaveInteractionBounds ===
namespace WaveInteractionBounds
section
open HarmonicCalculus Complex
variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
section
variable {s : StripData D}
structure Geometry (s : StripData D) (κ : ℝ) where
  radius : ℕ → D → ℝ
  radial : ℕ → D → D
  angular : ℕ → D → D
  axial : ℕ → D → D
  radial_class : UnweightedClass s (-κ) radial
  axial_class : UnweightedClass s 1 axial
  inverse_radius_class : UnweightedClass s 0 fun n x ↦ (radius n x)⁻¹
theorem Geometry.div_radius {ι : Type*} {κ} (G : Geometry s κ)
    {band : ι → ℕ} {K w α} {f : ι → D → ℂ}
    (hf : s.Jets band K w α f) :
    s.Jets band K w α (fun i x ↦ f i x / (G.radius (band i) x : ℂ)) := by
  simpa [div_eq_mul_inv, real_smul, mul_comm] using
    (G.inverse_radius_class.restrict_patch band).coefficient_smul hf
abbrev Family (D : Type*) := ℕ → D → ComplexVector
section
variable {κ} (G : Geometry s κ)
include κ G
def strippedTransport (a b : Family D) := fun n x i ↦
  a n x 0 * along (G.radial n) (b n · i) x +
    (a n x 1 / (G.radius n x : ℂ)) * angularGenerator (b n x) i +
    a n x 2 * along (G.axial n) (b n · i) x
end
end
end
end WaveInteractionBounds
-- === NavierStokes.HarmonicMeanInteraction ===
namespace HarmonicMeanInteraction
open HarmonicCalculus
open HarmonicResidual hiding Coefficients
open Complex
variable {D} [NormedAddCommGroup D] [NormedSpace ℝ D] {x : D} {j : ℤ} (a b : Coefficients D)
omit [NormedAddCommGroup D] in
@[simp] theorem coeff_add j x :
    (a + b) j x = a j x + b j x := rfl
@[simp] theorem constant_mul (f : D → ℂ) a j x :
    (constantCoefficient f * a) j x = f x * a j x :=
  congrFun (AddMonoidAlgebra.coeff_single_zero_mul ..) x
section
variable (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
theorem transport_constant_right
    a m j x i :
    transport g k Φ kp a (constantVector m) i j x =
      a 0 j x * along g.radial (m · i) x +
      (a 1 j x / (g.radius x : ℂ)) * angularGenerator (m x) i +
      a 2 j x * along g.axial (m · i) x := by
  have h c : (∀ V, differentiate V k Φ (constantCoefficient c) = constantCoefficient (along V c)) ∧ angularDifferentiate kp (constantCoefficient c) = 0 := by
    constructor <;> intros <;> ext j <;> by_cases j = 0 <;> simp_all [derivativeCoefficient, constantCoefficient, phaseFactor, along]
  simp [transport, constantVector, h, div_eq_mul_inv]
  fin_cases i
  all_goals simp [constantCoefficient, constantVector, angularGenerator, ← AddMonoidAlgebra.single_neg, -LaurentPolynomial.single_eq_C_mul_T]
def crossCoefficients
    m a := fun i ↦
  transport g k Φ kp (constantVector m) a i +
    transport g k Φ kp a (constantVector m) i
theorem nonlinear_mean_difference B m a p (hB : ∀ i, DfAt (B · i) x) (hm : ∀ i, DfAt (m · i) x) j i :
    nonlinearResidual g k Φ kp (constantVector $ B + m) a p i j x -
      nonlinearResidual g k Φ kp (constantVector B) a p i j x =
        crossCoefficients g k Φ kp m a i j x := by
  simp [nonlinearResidual, linearResidual, crossCoefficients,
    transport_constant_right, along_add _ (hB _) $ hm _]
  fin_cases i
  all_goals simp [angularGenerator, transport, constantVector, mul_assoc]
  all_goals ring
end
theorem realCoefficients_sub :
    realCoefficients (a - b) = realCoefficients a - realCoefficients b := by
  ext j x
  simp
  ring
omit [NormedAddCommGroup D] in
theorem realCoefficients_add :
    realCoefficients (a + b) = realCoefficients a + realCoefficients b := by
  ext
  simp
  ring
theorem nonconstant_apply_of_ne a (hj : j ≠ 0) (x : D) :
    nonconstant a j x = a j x := by
  unfold nonconstant
  simp_all
end HarmonicMeanInteraction
end

noncomputable section
open Filter Function Set CylindricalResidual LinearWaveResidual MeanIncrementBounds
open HarmonicCalculus
namespace TranslationOn

variable {D I : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {z : D} {E : Type} {Ω : Set D} {f : D → E}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] (hOm : IsOpen Ω)
theorem fderiv_eq {g} (hOm : IsOpen Ω)
    (h : ∀ x ∈ Ω, f (x + z) = g x) {x} (hx : x ∈ Ω) :
    rDeriv f (x + z) = rDeriv g x :=
  JetBounds.fderiv_translate $ eventually_of_mem (hOm.mem_nhds hx) h
end TranslationOn

-- === NavierStokes.CopyAngularInvariance ===
namespace CopyAngularInvariance
open TorusInverse CurlClassBounds
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {m : ℝ} {E P : Type} {R : D → ℝ}
def Invariant θ {E : Type} (f : D → E) :=
  ∀ x (t : ℝ), f (x + t • θ) = f x
def AffinePhase θ m (Φ : D → ℝ) :=
  ∀ x (t : ℝ), Φ (x + t • θ) = Φ x + m * t
namespace Invariant
variable {θ : D} {F G : Type} {f : D → E} {g : D → F}
theorem const (e : E) : Invariant θ (fun _ ↦ e) := fun _ _ ↦ rfl
theorem map (hf : Invariant θ f) (T : E → F) : Invariant θ (fun x ↦ T (f x)) := by
  grind [Invariant]
theorem map₂ (hf : Invariant θ f) (hg : Invariant θ g) (T : E → F → G) :
    Invariant θ fun x ↦ T (f x) $ g x := by
  grind [Invariant]
theorem component {ι : Type} {F : ι → Type} {f : D → ∀ i, F i}
    (hf : Invariant θ f) i : Invariant θ (f · i) := by grind [Invariant]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem tsum_invariant {ι : Type} {f : ι → D → E} (hf : ∀ i, Invariant θ $ f i) :
    Invariant θ (fun x ↦ ∑' i, f i x) := by
  grind [Invariant]
theorem along {V} (hf : Invariant θ f) (hV : Invariant θ V) :
    Invariant θ (along V f) := by
  simp_all [Invariant, HarmonicCalculus.along, ← fderiv_comp_add_right]
theorem directional_zero (hf : Invariant θ f) x : fderiv ℝ f x θ = 0 := by
  by_cases hd : DfAt f x
  exact lineDeriv_eq hd (hasDerivAt_const ..) $ hf x
  simp [fderiv_zero_of_not_differentiableAt hd]
end Invariant
namespace AffinePhase
variable {θ} {Φ : D → ℝ} (hPhiq : AffinePhase θ m Φ)
include hPhiq in
theorem directional_eq {x} (hd : DfAt Φ x) :
    fderiv ℝ Φ x θ = m :=
  lineDeriv_eq hd (.const_add _ $ hasDerivAt_const_mul m) $ hPhiq x
end AffinePhase
section
variable {θ} {Vr Vth Vz : D → D} {Φ : D → ℝ} {a : D → ComplexVector} (hR : Invariant θ R) (hr : Invariant θ Vr) (hth : Invariant θ Vth) (hz : Invariant θ Vz)
include hR hr hth hz
theorem phaseNormal_invariant
    (hPhiq : AffinePhase θ m Φ) :
    Invariant θ (phaseNormal R Vr Vth Vz Φ) := by
  unfold Invariant AffinePhase phaseNormal along at *
  simp_all [← fderiv_comp_add_right]
theorem realizedCoefficient_invariant
    (hPhiq : AffinePhase θ m Φ) (ha : Invariant θ a) K :
    Invariant θ (realizedCoefficient K R Vr Vth Vz Φ a) := by
  unfold Invariant AffinePhase realizedCoefficient curlRemainder cylindricalCurl coefficient phaseNormal along at *
  simp_all [← fderiv_comp_add_right]
end
theorem invariant_eq_zeroSlice [NormedAddCommGroup P] [NormedSpace ℝ P] {f : P × ℝ → E} (hf : Invariant ((0 : P), 1) f)
    p t : f (p, t) = f (p, 0) := by
  simpa using hf (p, 0) t
section
theorem base_invariant {θ b F G} (hR : Invariant θ R) (hb : Invariant θ b) (hF : Invariant θ F) (hG : Invariant θ G) :
    Invariant θ $ base R b F G := by
  simp_all [base, Invariant]
end
theorem _root_.NavierStokes.PhysicalParticularWave.mode_fullTurn {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {theta : E} {phi} {a} {slope} {m : ℤ} (hphi : AffinePhase theta slope phi) (ha : Invariant theta a) (hf : K * slope = (m : ℝ)) x :
    mode K phi a (x + (2 * Real.pi) • theta) = mode K phi a x := by
  simp [HarmonicCalculus.mode, ha x, carrier, hphi x, PhysicalGraphBounds.character_phase_add, mul_right_eq_self₀]
  left
  left
  rw [← HarmonicFields.character_period m]
  apply PhysicalGraphBounds.character_eq_of_mul_eq
  grind [HarmonicFields.period]

end CopyAngularInvariance

open ContinuousLinearMap
-- === NavierStokes.MeanChartCompatibility ===
namespace MeanChartCompatibility
open Complex Real
variable {S T : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T] (l : ℝ) (P : LinR S T) (h : ℝ)
def _root_.NavierStokes.PhysicalResidualNaturality.scalarEquiv (a : ℝ) (ha : a ≠ 0) : EquivR ℝ ℝ :=
  { LinearEquiv.smulOfNeZero ℝ ℝ a ha with
    invFun := (· / a)
    left_inv := fun x ↦ mul_div_cancel_left₀ x ha
    right_inv := fun x ↦ (mul_comm _ _).trans $ div_mul_cancel₀ x ha
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_id.div_const a }

end MeanChartCompatibility

-- === NavierStokes.PhysicalResidualBridge ===
namespace PhysicalResidualBridge
open AxisymmetricFields Real
open AxisymmetricResidual hiding scalarLaplacian
variable {t q} {u : VelocityField} {P : PressureField} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
abbrev graphResidual ε R Vr Vth Vz Vt :=
  nonlinearResidual ε R Vr Vth Vz Vt (0 : E → R3)
theorem graphResidual_apply ε R Vr Vth Vz Vt
    (a : E → R3) p x i :
    graphResidual ε R Vr Vth Vz Vt a p x i =
      along Vt (a · i) x + transport R Vr Vth Vz a a x i -
      ε * cylindricalVectorLaplacian R Vr Vth Vz a x i +
      gradient R Vr Vth Vz p x i := by
  unfold graphResidual nonlinearResidual linearResidual transport along
  simp
  ring
structure PullbackData (Ω : Set E) (U : Set F) (Γ : E → F)
    (l v : ℝ) (R : F → ℝ) (Vr Vth Vz Vt : F → F)
    (Sr Sth Sz St : E → E) (r : E → ℝ) : Prop where
  source_open : IsOpen Ω
  target_open : IsOpen U
  smooth : SmOn Γ Ω
  mapsTo : MapsTo Γ Ω U
  radial_smooth : SmOn Vr U
  angular_smooth : SmOn Vth U
  axial_smooth : SmOn Vz U
  radial : ∀ x ∈ Ω, rDeriv Γ x (Sr x) = l • Vr (Γ x)
  angular : ∀ x ∈ Ω, rDeriv Γ x (Sth x) = Vth (Γ x)
  axial : ∀ x ∈ Ω, rDeriv Γ x (Sz x) = l • Vz (Γ x)
  temporal : ∀ x ∈ Ω, rDeriv Γ x (St x) = (v * l) • Vt (Γ x)
  radius : ∀ x ∈ Ω, R (Γ x) = l * r x
section
variable {Ω U} {Γ : E → F} {l v R Vr Vth Vz Vt Sr Sth Sz St r}
  (G : PullbackData Ω U Γ l v R Vr Vth Vz Vt Sr Sth Sz St r) {x}
include G

theorem PullbackData.pullAlong {S V k}
    (h : ∀ y ∈ Ω, rDeriv Γ y (S y) = k • V (Γ y)) (c : ℝ) {f}
    (hf : SmOn f U) (hx : x ∈ Ω) :
    along S (fun y ↦ c * f (Γ y)) x = c * k * along V f (Γ x) := by
  rcases (hf.contDiffAt_open G.target_open $ G.mapsTo hx).diffAt with hf
  simp [along, fderiv_fun_comp x (hf.const_mul c) (G.smooth.contDiffAt_open G.source_open hx).diffAt, fderiv_const_mul hf, h x hx]
  ring

theorem PullbackData.divergence {a : F → R3} (hl : l ≠ 0)
    (ha : ∀ i, SmOn (a · i) U) (hx : x ∈ Ω) (hr : r x ≠ 0) :
    cylindricalDivergence r Sr Sth Sz (fun y i ↦ v * a (Γ y) i) x =
      v * l * cylindricalDivergence R Vr Vth Vz a (Γ x) := by
  cases id G
  simp_all [cylindricalDivergence, G.pullAlong G.radial v (ha 0), G.pullAlong (k := 1) (by simpa) v (ha 1), G.pullAlong G.axial v (ha 2)]
  field_simp
end

theorem graphResidual_scaled_viscosity {Ω U} {Γ}
    {l v ε μ} {R} {Vr Vth Vz Vt}
    {Sr Sth Sz St} {r : E → ℝ}
    (G : PullbackData Ω U Γ l v R Vr Vth Vz Vt Sr Sth Sz St r)
    (hl : l ≠ 0) (hmu : μ = v * ε / l)
    {a} {p : F → ℝ}
    (ha : ∀ i, SmOn (a · i) U)
    (hp : SmOn p U) {x} (hx : x ∈ Ω) (hr : r x ≠ 0) i :
    graphResidual μ r Sr Sth Sz St (fun y j ↦ v * a (Γ y) j)
      (fun y ↦ v ^ 2 * p (Γ y)) x i =
      v ^ 2 * l * graphResidual ε R Vr Vth Vz Vt a p (Γ x) i := by
  have key {S : E → E} {V k} (h : ∀ y ∈ Ω, rDeriv Γ y (S y) = _) :=
    And.intro (G.pullAlong h · hp hx) fun j ↦ And.intro (G.pullAlong h v (ha j) hx) fun hV : SmOn V U ↦
      (along_congr G.source_open (fun _ ↦ G.pullAlong h v (ha j)) hx).trans $
        G.pullAlong h (v * k) (contDiffOn_along G.target_open hV $ ha j) hx
  cases id G
  fin_cases i
  all_goals
    simp_all [graphResidual_apply, gradient, transport, cylindricalVectorLaplacian, angularGenerator, cylindricalLaplacian,
      key G.radial, key (k := 1) (by simpa), key G.axial, key G.temporal]
    field_simp

theorem _root_.NavierStokes.ParticularWaveAssembly.linearResidual_germ {K} [NormedDivisionRing K] [NormedAlgebra ℝ K]
    {a b} {p q : E → K} {x}
    (ha : a =ᶠ[𝓝 x] b) (hp : p =ᶠ[𝓝 x] q)
    ε R Vr Vth Vz Vt B :
    linearResidual ε R Vr Vth Vz Vt B a p =ᶠ[𝓝 x] linearResidual ε R Vr Vth Vz Vt B b q := by
  filter_upwards [ha, along_components_germ ha Vt, along_jet_germ ha hp Vr,
    along_jet_germ ha hp Vth, along_jet_germ ha hp Vz]
  unfold linearResidual transport gradient cylindricalVectorLaplacian cylindricalLaplacian
  simp_all

theorem _root_.NavierStokes.ParticularWaveAssembly.graphResidual_germ {a b : E → R3} {p q} {x}
    (ha : GermEq x a b) (hp : GermEq x p q) ε R Vr Vth Vz Vt :
    GermEq x (graphResidual ε R Vr Vth Vz Vt a p) (graphResidual ε R Vr Vth Vz Vt b q) := by
  filter_upwards [ParticularWaveAssembly.linearResidual_germ ha hp ε R Vr Vth Vz Vt 0, ha, along_components_germ ha Vr,
    along_components_germ ha Vth, along_components_germ ha Vz]
  unfold graphResidual nonlinearResidual transport
  simp_all

theorem physical_graphResidual {q}
    (hu : ContDiffAt ℝ 2 u (t, chart q)) (hp : DfAt P (t, chart q)) (hr : 0 < q 0) i :
    graphResidual 1 coordinateRadius (spaceDirection 0) (spaceDirection 1)
      (spaceDirection 2) physicalTimeDirection (fun z j ↦ velocityComponents u z j)
        (pressurePullback P) (t, q) i =
      frame (-(q 1)) (navierStokesResidual u P t (chart q)) i := by
  have ha : ContDiffAt ℝ 2 (velocityComponents u) _ :=
    (contDiff_frame.comp_contDiffAt _ (by fun_prop)).clm_apply $ hu.comp (t,q) $ cartesianCylinder_smooth.contDiffAt.of_le $ by simp
  let e0 := fun x ↦ u (t, x)
  have hw : ContDiffAt ℝ 2 (components e0) q := ha.comp q (by fun_prop)
  have dchart i : dCoord i chart = encode fun y ↦ pack (coordinateVector i 0) (projection 0 y * coordinateVector i 1) (coordinateVector i 2) :=
    funext fun y ↦ DFunLike.congr_fun (hasFDerivAt_chart y).fderiv _
  have hf : ContDiffAt ℝ 2 e0 _ :=
    hu.comp _ $ by fun_prop
  have hadv : frame (-(q 1)) (advection u t (chart q)) = _ :=
    frame_inverse' (q 1) _ ▸ cartesianDerivative_components (hf.differentiableAt two_ne_zero) hr.ne' _
  have hL : spatialLaplacian u t (chart q) = frame (q 1) (vectorLaplacian (components e0) q) := by
    trans scalarLaplacian (encode (components e0)) q
    · have hD := (hf.fderiv_right le_rfl).differentiableAt_one
      have chain i := ((hD.hasFDerivAt.comp q (hasFDerivAt_chart q)).clm_apply (((contDiff_chart.contDiffAt.fderiv_right le_rfl).clm_apply contDiffAt_const).differentiableAt_one).hasFDerivAt).congr_of_eventuallyEq ((hasFDerivAt_chart q).continuousAt.eventually (ev2 hf) |>.mono fun y hf ↦ congrArg (· (coordinateVector i)) (fderiv_fun_comp y hf (hasFDerivAt_chart y).differentiableAt)) |>.fderiv
      have hW c c' c'' := hasFDerivAt_pack (hasFDerivAt_const c q) ((projection 0).hasFDerivAt.mul_const c') $ hasFDerivAt_const c'' q
      unfold spatialLaplacian spatialDerivative scalarLaplacian dCoord e0 at *
      simp only [encode_components, chain, dchart, _root_.add_apply, ContinuousLinearMap.comp_apply, fderiv_encode (hW ..).differentiableAt, (hW ..).fderiv, fderiv_fun_comp q (hf.differentiableAt two_ne_zero) (hasFDerivAt_chart q).differentiableAt]
      simp [(hasFDerivAt_chart q).fderiv, chartJacobian, Fin.sum_univ_three, fderiv_clm_apply hD, frame_apply, pack, coordinateVector, connection]
      match_scalars <;> grind [cos_sq_add_sin_sq]
    clear hp
    rcases hw.differentiableAt two_ne_zero with hwD
    rcases (hw.fderiv_right le_rfl).differentiableAt_one with hDi
    unfold vectorLaplacian scalarLaplacian dCoord
    simp (disch := (try unfold DfAt); fun_prop) [(show _ =ᶠ[𝓝 q] encode _ from (ev2 hw).mono fun y hy ↦ fderiv_encode hy _).fderiv_eq, fderiv_encode, fderiv_fun_add,
      fderiv_fun_comp q connection.differentiableAt, coordinateVector]
    module
  have T j k := (along_germ ((ev2 ha).mono fun y ↦ along_map (projection j) (spaceDirection k)) _).self_of_nhds.trans $ (along_space_slice_component ((ha.fderiv_right le_rfl).clm_apply contDiffAt_const).differentiableAt_one k j).trans $ congrArg (· j) $ DFunLike.congr_fun (EventuallyEq.fderiv_eq ((ev2 ha).curry_nhds.self_of_nhds.mono fun y hy ↦ along_space_slice hy k)) _
  rcases ha.differentiableAt two_ne_zero with hd
  have htime j := (along_map (projection j) physicalTimeDirection hd).trans $ congrArg _ $ (hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t q))).unique $ (frame (-(q 1))).hasFDerivAt.comp_hasDerivAt t ((hu.differentiableAt two_ne_zero).comp t (differentiableAt_fun_id.prodMk (differentiableAt_const (chart q)))).hasDerivAt
  simp at *
  rw [graphResidual_apply, navierStokesResidual, map_add, PiLp.add_apply]
  congr 1
  · fin_cases i
    all_goals simp [transport, cylindricalVectorLaplacian, cylindricalLaplacian, along_space_slice_component hd, T, htime, hadv, hL, frame_inverse, angularGenerator, scalarLaplacian, vectorLaplacian, connection]
    all_goals ring1!
  fin_cases i <;> simp [gradient, along_space_slice (hp.comp (t,q) $ cartesianCylinder_smooth.diff _), coordinateRadius, pressurePullback, pressureGradient, dCoord, fderiv_fun_comp q (hp.fun_comp' _ ((differentiableAt_const t).prodMk differentiableAt_fun_id)) (contDiff_chart.diff _), (hasFDerivAt_chart q).fderiv, chartJacobian, Fin.sum_univ_three, frame_apply, pack, coordinateVector]
  field_simp

end PhysicalResidualBridge

-- === NavierStokes.PhysicalCurlCovariance ===
namespace PhysicalCurlCovariance
open CurlClassBounds PhysicalGraphBounds
open PolarCharts hiding chart radius
open CopyAngularInvariance Real SpatialCurl AxisymmetricResidual PhysicalResidualBridge HarmonicResidual

variable {t} {A : VelocityField} {q K z L} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {Φ : E → ℝ} {Ψ : F → ℝ} {G : ScaledGraph}
def realVector (a : ComplexVector) :=
  pack (a 0).re (a 1).re (a 2).re
@[simp] theorem realVector_apply a i :
    realVector a i = (a i).re := by
  unfold realVector
  fin_cases i <;> simp
theorem mode_scale_of_products {a b}
    {x} {y} {c : ℝ}
    (hp : K * Φ x = L * Ψ y) (ha : a x = c • b y) :
    mode K Φ a x = c • mode L Ψ b y := by
  unfold mode carrier
  simp_all [character_eq_of_mul_eq hp]
  ring
theorem vectorPotential_scale_of_products
    {r} {R} {Sr St Sz} {Vr Vt Vz}
    {a : E → ComplexVector} {A : F → ComplexVector} {x y} {b s c}
    (hK : K * b = L) (hp : K * Φ x = L * Ψ y)
    (hn : phaseNormal r Sr St Sz Φ x = (b * s) • phaseNormal R Vr Vt Vz Ψ y)
    (ha : a x = c • A y) :
    vectorPotential K r Sr St Sz Φ a x = (c / s) • vectorPotential L R Vr Vt Vz Ψ A y := by
  ext
  apply mode_scale_of_products hp
  subst_vars
  unfold coefficient inverseCarrier normalCoefficient normalCross
  simp_all [norm_smul, mul_pow]
  grind
section
variable (a j) (z : SpaceTime)
def polarInput :
    Plane :=
  PolarCharts.chart a j $ radialProjection z
def polarCoordinates : SpaceTime :=
  (z.1, pack (polarInput a j z).1 (polarInput a j z).2 $ z.2 2)
def validCylindrical : Set SpaceTime :=
  {z | 0 < z.2 0 ∧
    (z.2 1 - offset j) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) ∧
    polar (z.2 0, z.2 1) ∈ chartDomain a j}
theorem validCylindrical_open :
    IsOpen $ validCylindrical a j :=
  IsOpen.and (isOpen_lt continuous_const $ by fun_prop) $ (isOpen_Ioo.preimage $ by fun_prop).and $ (chartDomain_open a j).preimage $ polar_contDiff.continuous.comp $ by fun_prop
end

def cartesianDomain (a : ℝ) (j : Index) : Set SpaceTime :=
  radialProjection ⁻¹' chartDomain a j

theorem cartesianDomain_open a j : IsOpen $ cartesianDomain a j :=
  (chartDomain_open a j).preimage radialProjection.continuous

theorem vectorPotential_fullTurn {D} [NormedAddCommGroup D] [NormedSpace ℝ D] {θ} {R Vr Vth Vz} {Φ} {a : D → ComplexVector} {slope} {m : ℤ} (hR : Invariant θ R) (hr : Invariant θ Vr) (hth : Invariant θ Vth) (hz : Invariant θ Vz) (hPhiq : AffinePhase θ slope Φ) (ha : Invariant θ a) (hfreq : K * slope = (m : ℝ)) x :
    vectorPotential K R Vr Vth Vz Φ a (x + (2 * Real.pi) • θ) =
      vectorPotential K R Vr Vth Vz Φ a x := by
  ext
  apply PhysicalParticularWave.mode_fullTurn hPhiq ((phaseNormal_invariant hR hr hth hz hPhiq).map₂ ha (inverseCarrier K • normalCoefficient · · _)) hfreq
variable {a : ℝ} (ha : 0 < a) (j)
include ha
theorem polarCoordinates_smooth :
    Sm $ polarCoordinates a j := by
  have := chart_contDiff ha j
  unfold polarCoordinates polarInput pack Sm
  generalize PolarCharts.chart a j = g at *
  fun_prop
end PhysicalCurlCovariance

end

noncomputable section
open Filter Function Set
-- === NavierStokes.SignedStressPrimitive ===
namespace SignedStressPrimitive
open IntegratedMeanBalances PressureStream TransportPrimitive
variable {r : ℝ}
structure Patch where
  a : ℝ
  b : ℝ
  left : ℝ
  right : ℝ
  a_pos : 0 < a
  a_lt_left : a < left
  left_lt_right : left < right
  right_lt_b : right < b
section
variable (P : Patch)
theorem Patch.a_lt_b : P.a < P.b :=
  P.a_lt_left.trans $ P.left_lt_right.trans P.right_lt_b
def density :=
  rho P.left_lt_right
theorem density_contDiff : Sm $ density P :=
  rho_contDiff _
def cutoff r :=
  ∫ x in 0..r, density P x
theorem cutoff_zero (hr : r ≤ P.left) : cutoff P r = 0 :=
  intervalIntegral.integral_zero_ae $ .of_forall fun _ hx ↦ by
    by_contra hn
    grind [P.a_pos, P.a_lt_left, interior_Icc, interior_maximal (rho_support ..) (density_contDiff P).continuous.isOpen_support hn]
theorem cutoff_one (hr : P.right ≤ r) : cutoff P r = 1 :=
  (radialIntegral_eq_whole (density_contDiff P).continuous $ subset_trans (rho_support ..) $ Icc_subset_Icc (lt_trans P.a_pos P.a_lt_left).le hr).trans $ ContDiffBump.integral_normed _
end
variable {E : Type} [NormedAddCommGroup E]
section
variable [NormedSpace ℝ E]
def lengthScale (q : E → ℝ) p := Real.sqrt $ q p
section
variable (P : Patch) (e) (q : E → ℝ)
def physicalDensity (z : ℝ × E) :=
  density P (z.1 / lengthScale q z.2) / lengthScale q z.2 / z.1 ^ e
section
variable (F : ℝ × E → ℝ) (z : ℝ × E)
def physicalBump :=
  physicalDensity P e q z * radialMoment e F z.2
def physicalAdjusted :=
  F z - physicalBump P e q F z
/-- The signed stress primitive with the patch cutoff pulled back to physical radius. -/
def physicalSigma :=
  let l := lengthScale q z.2
  if l = 0 then 0 else
    -compactIntegral (fun R ↦ cutoff P (R / l)) 0 0
      (fun y ↦ y.1 ^ e * F (y.1, z.2)) z /
      (l * positiveRadius (P.a / 4) (z.1 / l)) ^ e
end
end
def physicalBarSigma P e (q : E → ℝ) F :=
  physicalSigma P e q $ torusAverage F
end
end SignedStressPrimitive

-- === NavierStokes.PhysicalResidualNaturality ===
namespace PhysicalResidualNaturality
open HarmonicResidual hiding Coefficients
open HarmonicFields HarmonicCalculus Finset Complex
variable {kr : ℝ} {D E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
@[simp] theorem scalarEquiv_apply a (ha : a ≠ 0) (x : ℝ) :
    scalarEquiv a ha x = a * x := rfl
theorem along_pull (e : EquivR D E) (a b : ℝ) V W
    (f : E → F) x (hV : e (V x) = b • W (e x)) :
    along V (fun y ↦ a • f (e y)) x = (a * b) • along W f (e x) := by
  simp [along, ← Pi.smul_def, ← comp_def, fderiv_const_smul_field, e.comp_right_fderiv, hV, smul_smul]
/-- Agreement under a chart map and a scalar weight, used for fields and modes. -/
def ScaledOn {X Y F : Type*} [SMul ℝ F] (U : Set X) (e : X → Y) (a : ℝ)
    (f : X → F) (g : Y → F) := ∀ x ∈ U, f x = a • g (e x)
namespace ScaledOn
variable {X Y F : Type*} [AddCommGroup F] [Module ℝ F] {U : Set X} {e : X → Y}
  {a b : ℝ} {f u : X → F} {g v : Y → F}
theorem reweight (h : ScaledOn U e a f g) (hab : a = b) : ScaledOn U e b f g := hab ▸ h
theorem add (h : ScaledOn U e a f g) (hu : ScaledOn U e a u v) :
    ScaledOn U e a (f + u) (g + v) := by simp_all [ScaledOn, smul_add]
theorem sub (h : ScaledOn U e a f g) (hu : ScaledOn U e a u v) :
    ScaledOn U e a (f - u) (g - v) := by simp_all [ScaledOn, smul_sub]
theorem neg (h : ScaledOn U e a f g) :
    ScaledOn U e a (-f) (-g) := by simp_all [ScaledOn]
end ScaledOn

theorem ScaledOn.along {U} {e : EquivR D E} {a b} {V : D → D} {W : E → E}
    {f : D → F} {g : E → F} (hU : IsOpen U) (hf : ScaledOn U e a f g)
    (hV : ∀ x ∈ U, e (V x) = b • W (e x)) :
    ScaledOn U e (a*b) (along V f) (along W g) :=
  fun x hx ↦ along_pull e a b V W g x (hV x hx) ▸ along_congr hU hf hx

abbrev CoefficientsOn (U : Set D) (φ : D → E) (a : ℝ)
    (c : Coefficients D) (d : Coefficients E) :=
  ∀ j, ScaledOn U φ a (c j) (d j)
variable {e : EquivR D E} {φ : D → E} {v : E} {U : Set D} {d : Coefficients E} {V : D → D} {W : E → E} {a b : ℝ} {c1 c2 d1 d2}
namespace CoefficientsOn
theorem reweight {c} (hc : CoefficientsOn U φ a c d) (hab : a = b) : CoefficientsOn U φ b c d := hab ▸ hc
theorem add (h1 : CoefficientsOn U φ a c1 d1) (h2 : CoefficientsOn U φ a c2 d2) :
    CoefficientsOn U φ a (c1 + c2) (d1 + d2) := fun j ↦ (h1 j).add $ h2 j
theorem sub (h1 : CoefficientsOn U φ a c1 d1) (h2 : CoefficientsOn U φ a c2 d2) :
    CoefficientsOn U φ a (c1 - c2) (d1 - d2) := fun j ↦ (h1 j).sub $ h2 j
theorem constant
    (h : ∀ x ∈ U, f x = a • g (φ x)) :
    CoefficientsOn U φ a (constantCoefficient f) (constantCoefficient g) := by
  intro j x
  simp_all [constantCoefficient, ite_apply]
theorem mul
    (h1 : CoefficientsOn U φ a c1 d1) (h2 : CoefficientsOn U φ b c2 d2) :
    CoefficientsOn U φ (a*b) (c1*c2) (d1*d2) := by
  intro j x hx
  rw [convolution_apply_on c1 c2 subset_union_left,
    convolution_apply_on d1 d2 subset_union_right, smul_sum]
  simp [h1 _ x hx, h2 _ x hx, mul_mul_mul_comm]
  rfl
theorem differentiate (hU : IsOpen U) (hφ : ∀ x, φ x = e x + v)
    (hV : ScaledOn U φ b (e ∘ V) W)
    (hphase : ScaledOn U φ kr (k • Phi) Psi)
    (hc : CoefficientsOn U φ a c d) :
    CoefficientsOn U φ (a*b) (differentiate V k Phi c) (differentiate W kr Psi d) := by
  cases funext hφ
  intro j x hx
  have pull {A} [RCLike A] {u f} {g : E → A} (hf : ScaledOn U e u f (g $ · + v)) := hf.along (W := (W $ · + v)) hU hV x hx
  have := congrArg ofReal $ pull hphase
  simp [derivativeCoefficient, pull (hc j), hc j x hx, phaseFactor]
  simp_all [along, fderiv_const_smul_field, fderiv_comp_add_right]
  grind
theorem negate (h : CoefficientsOn U φ a c d) : CoefficientsOn U φ a (-c) (-d) := (h · |>.neg)
variable {c} (hc : CoefficientsOn U φ a c d)
include hc
theorem angular
    k : CoefficientsOn U φ a (angularDifferentiate k c) (angularDifferentiate k d) := by
  intro j x hx
  simp [hc j x hx]
  ring
theorem realCoefficients :
    CoefficientsOn U φ a (realCoefficients c) $ realCoefficients d := by
  intro j x hx
  simp [hc _ x hx]
  ring
end CoefficientsOn
structure AffineFrameOn (U : Set D) (e : EquivR D E) (φ : D → E) (c l : ℝ)
    (g : Frame D) (r : Frame E) : Prop where
  radial : ∀ x ∈ U, e (g.radial x) = l • r.radial (φ x)
  axial : ∀ x ∈ U, e (g.axial x) = l • r.axial (φ x)
  time : ∀ x ∈ U, e (g.time x) = (c*l) • r.time (φ x)
  radius : ∀ x ∈ U, r.radius (φ x) = l * g.radius x
  viscosity : g.viscosity * l = c * r.viscosity
abbrev FrameOn (U : Set D) (e : EquivR D E) := AffineFrameOn U e e

end PhysicalResidualNaturality

end
end NavierStokes
