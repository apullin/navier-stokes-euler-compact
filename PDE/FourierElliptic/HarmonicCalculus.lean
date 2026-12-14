import PDE.FourierElliptic.CylindricalCalculus
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Angular harmonic calculus

Derivatives along fields, angular modes `a·e^{iκΦ}`, angular Fourier-coefficient algebra with
band limits and conjugate symmetry, linear wave residuals with WKB mode splitting, fiber
localization, and the coefficient-residual calculus of moving frames.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
open scoped ContDiff Topology ComplexConjugate
namespace NavierStokes
open RadialAlias ProblemStatement
noncomputable section
open Filter Function MeasureTheory Set WeightedClasses Finset PressureStream RadialPullback TransportPrimitive
-- === NavierStokes.HarmonicCalculus ===
abbrev ComplexVector := Fin 3 → ℂ
namespace HarmonicCalculus
open Complex PhysicalGraphBounds
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F} [NormedAddCommGroup F] [NormedSpace ℝ F] {x : E} {U}
def along (V : E → E) (f : E → F) x :=
  rDeriv f x $ V x
section
variable {V : E → E} {f g : E → F} (κ : ℝ) {Φ : E → ℝ} {a : E → ℂ}
theorem contDiffOn_along {f : E → F}
    (hU : IsOpen U) (hV : SmOn V U) (hf : SmOn f U) :
    SmOn (along V f) U :=
  (hf.fderiv_of_isOpen hU le_rfl).clm_apply hV
theorem along_germ (h : GermEq x f g) V :
    GermEq x (along V f) (along V g) :=
  h.fderiv.mono fun _ h ↦ DFunLike.congr_fun h _

theorem along_congr (hU : IsOpen U) (hfg : EqOn f g U) (hx : x ∈ U) :
    along V f x = along V g x :=
  (along_germ (eventually_of_mem (hU.mem_nhds hx) hfg) V).self_of_nhds
variable (V)
theorem contDiffAt_along {V} {f : E → F}
    (hV : SmAt V x) (hf : SmAt f x) :
    SmAt (along V f) x :=
  (hf.fderiv_right le_rfl).clm_apply hV
theorem along_add {f g : E → F}
    (hf : DfAt f x) (hg : DfAt g x) :
    along V (fun y ↦ f y + g y) x = along V f x + along V g x := by
  simp [along, fderiv_fun_add hf hg]
theorem eventually_differentiableAt {f : E → F} (hf : SmAt f x) :
    ∀ᶠ y in 𝓝 x, DfAt f y :=
  ev2 $ hf.of_le $ by simp

theorem along_map {G} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : LinR F G) V {f} (hf : DfAt f x) :
    along V (L $ f ·) x = L (along V f x) := by
  simp [along, fderiv_fun_comp, hf]
theorem along_mul {A} [NormedCommRing A] [NormedAlgebra ℝ A] {f g : E → A}
    (hf : DfAt f x) (hg : DfAt g x) :
    along V (fun y ↦ f y * g y) x = along V f x * g x + f x * along V g x := by
  simp [along, fderiv_fun_mul hf hg]
  ring
theorem along_const_mul (c : ℂ) {f}
    (hf : DfAt f x) :
    along V (c * f ·) x = c * along V f x := by
  simp [along, fderiv_const_mul hf]
theorem along_ofReal {f : E → ℝ} :
    along V (fun y ↦ (f y : ℂ)) = (ofReal ∘ along V f) := by
  funext x
  by_cases h : DfAt f x
  exact along_map ofRealCLM V h
  simp [along, fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt (h ∘ reCLM.differentiableAt.comp x : ¬ DfAt (ofReal $ f ·) x)]
export PhysicalGraphBounds (phaseFactor)
def carrier (κ : ℝ) (Φ : E → ℝ) x :=
  character κ (Φ x)
@[simp] theorem carrier_ne_zero κ (Φ : E → ℝ) x :
    carrier κ Φ x ≠ 0 := exp_ne_zero _
def mode κ Φ (a : E → ℂ) x :=
  a x * carrier κ Φ x
theorem contDiffOn_mode
    (hPhiq : SmOn Φ U) (ha : SmOn a U) :
    SmOn (mode κ Φ a) U := ha.mul $ (character_smooth κ).comp_contDiffOn hPhiq
theorem along_mode (hPhiq : DfAt Φ x) (ha : DfAt a x) :
    along V (mode κ Φ a) x =
      (along V a x + phaseFactor κ * ofReal (along V Φ x) * a x) *
        carrier κ Φ x := by
  rcases (character_hasDerivAt κ $ Φ x).hasFDerivAt.comp x hPhiq.hasFDerivAt with h
  erw [along_mul V ha h.differentiableAt]
  simp [along, h.fderiv, carrier]
  ring
variable {D E I : Type*} {x : D} {a b : D → I → E} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem along_components_germ [Finite I] (h : GermEq x a b) V :
    ∀ᶠ y in 𝓝 x, ∀ i, along V (a · i) y = along V (b · i) y :=
  eventually_all.mpr fun i ↦ along_germ (h.fun_comp (· i)) V

theorem along_jet_germ [Finite I] {p q : D → E}
    (h : GermEq x a b) (hp : GermEq x p q) V :
    ∀ᶠ y in 𝓝 x, (∀ i, along V (a · i) y = along V (b · i) y) ∧
      (∀ i, along V (along V (a · i)) y = along V (along V (b · i)) y) ∧
      along V p y = along V q y :=
  have h1 := along_components_germ h V
  h1.and $ (along_components_germ (h1.mono fun _ ↦ funext) V).and $ along_germ hp V
end
variable (R : E → ℝ) {V} (Vr Vth Vz : E → E) {a b : E → Fin 3 → F}
def cylindricalLaplacian Vr Vth Vz
    (f : E → F) x :=
  along Vr (along Vr f) x + (R x)⁻¹ • along Vr f x +
    (R x ^ 2)⁻¹ • along Vth (along Vth f) x + along Vz (along Vz f) x

def phaseNormal (Vr Vth Vz : E → E) (Φ : E → ℝ) (x : E) : EuclideanSpace ℝ (Fin 3) :=
  !₂[along Vr Φ x, along Vth Φ x / R x, along Vz Φ x]
def normalDot (n : EuclideanSpace ℝ (Fin 3)) (a : ComplexVector) :=
  (n 0 : ℂ) * a 0 + (n 1 : ℂ) * a 1 + (n 2 : ℂ) * a 2
def vectorMode κ Φ (a : E → ComplexVector)
    x := fun i ↦ mode κ Φ (a · i) x
def angularGenerator [Neg V] [Zero V] (a : Fin 3 → V) : Fin 3 → V :=
  ![-a 1, a 0, 0]
@[simp] theorem angularGenerator_zero [AddGroup V] :
    angularGenerator (0 : Fin 3 → V) = 0 := by
  simp [angularGenerator]
def cylindricalVectorLaplacian {K} [NormedRing K] [NormedAlgebra ℝ K]
    Vr Vth Vz (a : E → Fin 3 → K) x := fun i ↦
  cylindricalLaplacian R Vr Vth Vz (a · i) x + (R x ^ 2)⁻¹ •
    (2 * angularGenerator (fun j ↦ along Vth (a · j) x) i +
      angularGenerator (angularGenerator $ a x) i)
def cylindricalDivergence
    (a : E → Fin 3 → F) x :=
  along Vr (a · 0) x + (R x)⁻¹ • a x 0 +
    (R x)⁻¹ • along Vth (a · 1) x + along Vz (a · 2) x
theorem divergence_add (ha : ∀ i, DfAt (a · i) x) (hb : ∀ i, DfAt (b · i) x) :
    cylindricalDivergence R Vr Vth Vz (a + b) x =
      cylindricalDivergence R Vr Vth Vz a x + cylindricalDivergence R Vr Vth Vz b x := by
  simp [cylindricalDivergence, along_add, *]
  abel
theorem divergence_germ (ha : GermEq x a b) :
    GermEq x (cylindricalDivergence R Vr Vth Vz a) (cylindricalDivergence R Vr Vth Vz b) := by
  filter_upwards [ha, along_components_germ ha Vr, along_components_germ ha Vth,
    along_components_germ ha Vz]
  unfold cylindricalDivergence
  simp_all
end HarmonicCalculus

-- === NavierStokes.HarmonicFields ===
namespace HarmonicFields
open AddMonoidAlgebra Complex HarmonicCalculus Multiplicative Finsupp Int PhysicalGraphBounds
abbrev Coefficients (α : Type*) := AddMonoidAlgebra (α → ℂ) ℤ
instance {α : Type*} : CoeFun (Coefficients α) (fun _ ↦ ℤ → α → ℂ) :=
  ⟨fun c ↦ c.coeff⟩
abbrev Coefficients.support {α} (c : Coefficients α) := c.coeff.support
abbrev Coefficients.sum {α M} [AddCommMonoid M] (c : Coefficients α)
    (f : ℤ → (α → ℂ) → M) := c.coeff.sum f
variable {kp : ℤ} (j : ℤ) {α : Type*} (c : Coefficients α) (x : α) (φ : ℝ) {d : Coefficients α} (a : α → ℂ) {E} [NormedAddCommGroup E] [NormedSpace ℝ E] (V : E → E) (k : ℝ) (Φ : E → ℝ)
abbrev character := PhysicalGraphBounds.character (j : ℝ) φ
@[simp] theorem character_zero : character 0 φ = 1 := by
  simp [character, PhysicalGraphBounds.character, phaseFactor]
export PhysicalGraphBounds (character_phase_add)
theorem character_int_mul (j kp : ℤ) θ :
    character j ((kp : ℝ) * θ) = character (j * kp) θ :=
  character_eq_of_mul_eq (by push_cast; ring)
def evaluateHom :=
  liftNCRingHom (Pi.evalRingHom (fun _ ↦ ℂ) x)
    ⟨⟨fun j ↦ character (toAdd j) φ, character_zero φ⟩, by
         simp [PhysicalGraphBounds.character, phaseFactor, add_mul, exp_add]⟩
    fun _ _ ↦ mul_comm ..
def evaluate :=
  c.sum fun j a ↦ a x * character j φ
theorem evaluate_single j a x φ :
    evaluate (single j a : Coefficients α) x φ = a x * character j φ := by
  unfold evaluate
  exact Finsupp.sum_single_index $ by simp
theorem evaluate_over s
    (hs : c.support ⊆ s) x φ :
    evaluate c x φ = ∑ j ∈ s, c j x * character j φ := by
  apply sum_subset hs
  simp_all
def field (Φ : α → ℝ)
    (kp : ℤ) (p : α × ℝ) := evaluate c p.1 $ k * Φ p.1 + (kp : ℝ) * p.2
theorem field_expansion Φ
    kp x θ :
    field c k Φ kp (x, θ) =
      ∑ j ∈ c.support, c j x * character j (k * Φ x) * character (j * kp) θ := by
  unfold field evaluate
  simp [sum, character_phase_add, character_int_mul, mul_assoc]
theorem field_mul c d k (Φ : α → ℝ)
    kp p :
    field (c * d) k Φ kp p = field c k Φ kp p * field d k Φ kp p :=
  map_mul (evaluateHom _ _) c d
theorem field_angular_continuous
    Φ kp x : Continuous fun θ ↦ field c k Φ kp (x, θ) := by
  simp [field_expansion, PhysicalGraphBounds.character]
  fun_prop
def period := 2 * Real.pi
def angularMean (f : ℝ → ℂ) :=
  (period : ℂ)⁻¹ * ∫ θ in 0..period, f θ
theorem character_period j : character j period = 1 :=
  exp_eq_one_iff.2 ⟨j, by
    unfold period phaseFactor
    simp
    ring⟩
theorem field_angular_periodic
    Φ kp x :
    Periodic (fun θ ↦ field c k Φ kp (x, θ)) period := by
  intro
  simp only [field_expansion, character_phase_add, character_period, mul_one]
theorem angularMean_field Φ (hkp : kp ≠ 0) x :
    angularMean (fun θ ↦ field c k Φ kp (x, θ)) = c 0 x := by
  have mean_character A j :
      angularMean (A * character j ·) = if j = 0 then A else 0 := by
    have := character_period j
    split_ifs
    all_goals simp_all [angularMean, PhysicalGraphBounds.character, phaseFactor, integral_exp_mul_complex, period]
    field_simp
  unfold angularMean at *
  simp only [field_expansion]
  rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
  simp_all
  intros
  apply Continuous.intervalIntegrable
  unfold character PhysicalGraphBounds.character
  fun_prop
theorem convolution_apply (c d : Coefficients α) m x :
    (c * d) m x = ∑ j ∈ c.support, c j x * d (m - j) x := by
  simp [coeff_mul_apply_left, sum, sub_eq_neg_add]
theorem convolution_apply_on {K} (a b : Coefficients α)
    (ha : a.support ⊆ K) j x :
    (a * b) j x = ∑ k ∈ K, a k x * b (j-k) x := by
  rw [convolution_apply]
  apply sum_subset ha
  simp_all
def conjugateReverse : Coefficients α :=
  ofCoeff <| equivMapDomain (Equiv.neg ℤ)
    $ mapRange (fun a ↦ fun x ↦ conj $ a x) (by aesop) c.coeff
def ConjugateSymmetric :=
  ∀ j x, c (-j) x = conj (c j x)
variable {c}
def BandLimited (c : Coefficients α) (N : ℕ) : Prop :=
  ∀ j ∈ c.support, j.natAbs ≤ N

theorem BandLimited.conjugateReverse {c : Coefficients α} {N} (hc : BandLimited c N) :
    BandLimited (conjugateReverse c) N := by
  intro j hj
  simpa using hc (-j) $ by simp_all [HarmonicFields.conjugateReverse, funext_iff]
theorem BandLimited.mono {M N}
    (hc : BandLimited c M) (hMN : M ≤ N) : BandLimited c N :=
  by grind [BandLimited]
theorem BandLimited.add {N}
    (hc : BandLimited c N) (hd : BandLimited d N) : BandLimited (c + d) N := by
  intro j hj
  have := support_add hj
  aesop
theorem BandLimited.mul {M N}
    (hc : BandLimited c M) (hd : BandLimited d N) : BandLimited (c * d) (M + N) :=
  by grind [BandLimited, Finset.mem_add, support_coeff_mul_subset]
def constantCoefficient : Coefficients α :=
  single 0 a
theorem band_constantCoefficient :
    BandLimited (constantCoefficient a) 0 := by
  unfold BandLimited constantCoefficient
  simp
theorem character_eq_carrier j k (Φ : E → ℝ) x :
    character j (k * Φ x) = carrier (k * (j : ℝ)) Φ x :=
  character_eq_of_mul_eq (by ring)
def derivativeCoefficient
    (j : ℤ) a x :=
  along V a x + phaseFactor (k * (j : ℝ)) *
    ofReal (along V Φ x) * a x
def differentiate
    (c : Coefficients E) : Coefficients E :=
  ofCoeff <| onFinset c.support (fun j ↦ derivativeCoefficient V k Φ j $ c j) $ by
    intro j hj
    by_contra hnot
    apply hj
    rw [notMem_support_iff.mp hnot]; ext x; simp [derivativeCoefficient, along]
@[simp] theorem differentiate_apply c j :
    differentiate V k Φ c j = derivativeCoefficient V k Φ j (c j) := rfl
def angularDifferentiate (kp : ℤ) (c : Coefficients α) :
    Coefficients α :=
  ofCoeff <| onFinset c.support (fun j x ↦ ((j * kp : ℤ) : ℂ) * I * c j x) $ by
    intro j hj
    by_contra hn
    apply hj
    funext x
    simp_all
@[simp] theorem angularDifferentiate_apply kp c j (x : α) :
    angularDifferentiate kp c j x = ((j * kp : ℤ) : ℂ) * I * c j x := rfl
end HarmonicFields
-- === NavierStokes.LinearWaveResidual ===
namespace LinearWaveResidual
open HarmonicCalculus Complex CylindricalResidual
variable {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ComplexVector} {p}
def timeDirection (ε : ℝ) (Vf Vs : E → E) x :=
  Vf x - ε • Vs x
section
variable (R b F G : E → ℝ) (x : E) (Vr Vth Vz)
def base : R3 :=
  ![b x, R x * F x, G x]
def complexBase :=
  fun i ↦ (base R b F G x i : ℂ)
def transport {K} [NormedDivisionRing K] [NormedAlgebra ℝ K]
    (u v : E → Fin 3 → K) (x : E) : Fin 3 → K := fun i ↦
  u x 0 * along Vr (v · i) x +
    (u x 1 / algebraMap ℝ K (R x)) * (along Vth (v · i) x + angularGenerator (v x) i) +
    u x 2 * along Vz (v · i) x
def gradient {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (p : E → V) (x : E) : Fin 3 → V :=
  ![along Vr p x, (R x)⁻¹ • along Vth p x, along Vz p x]
end
section
variable {K} [NormedDivisionRing K] [NormedAlgebra ℝ K]
    (ε R Vr Vth Vz Vt) (B a : E → Fin 3 → K) (p : E → K) (x)
def linearResidual : Fin 3 → K := fun i ↦
  along Vt (a · i) x + transport R Vr Vth Vz B a x i +
    transport R Vr Vth Vz a B x i + gradient R Vr Vth Vz p x i -
    algebraMap ℝ K ε * cylindricalVectorLaplacian R Vr Vth Vz a x i

def nonlinearResidual : Fin 3 → K :=
  linearResidual ε R Vr Vth Vz Vt B a p x + transport R Vr Vth Vz a a x
end

def shear (R F G : E → ℝ) (Vr : E → E)
    (a : E → ComplexVector) (x : E) : ComplexVector :=
  ![-2 * (F x : ℂ) * a x 1,
    ofReal (2 * F x + R x * along Vr F x) * a x 0,
    ofReal (along Vr G x) * a x 0]
def baseDerivativeRemainder R b F G Vr Vz
    (a : E → ComplexVector) x := fun i ↦
  ![a x 0 * ofReal (along Vr b x), (b x : ℂ) / (R x : ℂ) * a x 1, 0] i +
    a x 2 * ofReal (along Vz (base R b F G · i) x)
def materialPhaseDefect (b F G : E → ℝ) Vr Vth Vz Vt
    Φ x :=
  along Vt Φ x + b x * along Vr Φ x + F x * along Vth Φ x + G x * along Vz Φ x
def slowTransport (ε : ℝ) (b G : E → ℝ) Vs Vr Vz
    (a : E → ComplexVector) x := fun i ↦
  -(ε : ℂ) * along Vs (a · i) x +
    (b x : ℂ) * along Vr (a · i) x +
    (G x : ℂ) * along Vz (a · i) x
def strippedPressureGradient {V} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Vr Vz : E → E) (p : E → V) (x : E) : Fin 3 → V :=
  ![along Vr p x, 0, along Vz p x]
def viscousRemainder R Vr Vth Vz κ
    Φ (a : E → ComplexVector) x := fun i ↦
  along Vr (along Vr (a · i)) x + (R x)⁻¹ • along Vr (a · i) x +
    along Vz (along Vz (a · i)) x +
    (R x ^ 2)⁻¹ • angularGenerator (angularGenerator $ a x) i +
    2 * phaseFactor κ *
      (ofReal (phaseNormal R Vr Vth Vz Φ x 0) * along Vr (a · i) x +
        ofReal (phaseNormal R Vr Vth Vz Φ x 2) * along Vz (a · i) x) +
    phaseFactor κ * ofReal
      (along Vr (phaseNormal R Vr Vth Vz Φ · 0) x +
        phaseNormal R Vr Vth Vz Φ x 0 / R x +
        along Vz (phaseNormal R Vr Vth Vz Φ · 2) x) * a x i +
    2 * phaseFactor κ * ofReal (phaseNormal R Vr Vth Vz Φ x 1 / R x) *
      angularGenerator (a x) i
def principal ε κ R F G Vr Vth Vz Vf
    Φ a (p : E → ℂ) x := fun i ↦
  along Vf (a · i) x + shear R F G Vr a x i +
    ofReal (ε * κ ^ 2 * ‖phaseNormal R Vr Vth Vz Φ x‖ ^ 2) * a x i +
    phaseFactor κ * ofReal (phaseNormal R Vr Vth Vz Φ x i) * p x
def remainder ε κ R b F G Vr Vth Vz Vf Vs
    Φ a p (x : E) := fun i ↦
  slowTransport ε b G Vs Vr Vz a x i +
    phaseFactor κ * ofReal
      (materialPhaseDefect b F G Vr Vth Vz (timeDirection ε Vf Vs) Φ x) * a x i +
    baseDerivativeRemainder R b F G Vr Vz a x i + strippedPressureGradient Vr Vz p x i -
    (ε : ℂ) * viscousRemainder R Vr Vth Vz κ Φ a x i

def realLift (a : E → R3) x := fun i ↦ (a x i : ℂ)

variable (ε R Vr Vth Vz Vt) (B a : E → Fin 3 → ℝ) (p : E → ℝ) (x i) in
theorem linearResidual_ofReal :
    linearResidual ε R Vr Vth Vz Vt (realLift B) (realLift a) (fun y ↦ (p y : ℂ)) x i =
      ofReal (linearResidual ε R Vr Vth Vz Vt B a p x i) := by
  unfold linearResidual transport gradient cylindricalVectorLaplacian cylindricalLaplacian realLift angularGenerator
  fin_cases i
  all_goals simp [along_ofReal, comp_def, mul_add]

theorem realMap_linearResidual (L : LinR ℂ ℝ) {U} ε R {Vr Vth Vz} Vt {B x} (hU : IsOpen U) (hr : SmOn Vr U) (hth : SmOn Vth U) (hz : SmOn Vz U) (ha : ∀ i, SmOn (fun y ↦ a y i) U) (hp : DfAt p x) (hx : x ∈ U) :
    (fun i ↦ L $ linearResidual ε R Vr Vth Vz Vt (realLift B) a p x i) =
      linearResidual ε R Vr Vth Vz Vt B
        (fun y i ↦ L $ a y i) (fun y ↦ L $ p y) x := by
  ext i
  fin_cases i
  all_goals simp_all (maxDischargeDepth := 3) [linearResidual, transport, realLift, cylindricalLaplacian,
      gradient, cylindricalVectorLaplacian, angularGenerator, along_ofReal, along_map, contDiffOn_along, (ContDiffOn.contDiffAt_open · hU hx |>.diffAt),
      along_congr hU fun y hy ↦ along_map L _ ((ha _).contDiffAt_open hU hy).diffAt,
      ← real_smul, mul_comm (a _ _), div_eq_mul_inv, ← ofReal_inv, two_mul, mul_add]
  all_goals ring
def spaceDirection (i : Fin 3) (_ : SpaceTime) : SpaceTime :=
  (0, coordinateVector i)
def physicalTimeDirection (_ : SpaceTime) : SpaceTime := (1, 0)
def coordinateRadius (x : SpaceTime) : ℝ := x.2 0
variable {W} [NormedAddCommGroup W] [NormedSpace ℝ W]
theorem along_space_slice {f : SpaceTime → W} {t} {q} (hf : DfAt f (t, q)) i :
    along (spaceDirection i) f (t, q) = dCoord i (fun y ↦ f (t, y)) q :=
  DFunLike.congr_fun (ResidualStability.space_fderiv_eq_full hf).symm _
theorem along_space_slice_component {a : VelocityField} {t q} (ha : DfAt a (t,q)) i j :
    along (spaceDirection i) (a · j) (t,q) = dCoord i (fun y ↦ a (t,y)) q j :=
  along_space_slice ha i ▸ along_map (AxisymmetricFields.projection j) _ ha
end LinearWaveResidual
-- === NavierStokes.CorrectionState ===
section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
open HarmonicFields
-- === NavierStokes.PhysicalMeanDomain ===
namespace PhysicalMeanDomain
open WeightedRadialPrimitive MeanMomentBounds Real TemporalMeanUpdate
variable {S V : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {a b} {U : Set S} [NormedAddCommGroup V] [NormedSpace ℝ V]
def slowDomain (U : Set S) : Set (Lift S) :=
  {p | p.slowPair ∈ U}
theorem slowDomain_open (hU : IsOpen U) : IsOpen (slowDomain U) :=
  hU.preimage $ continuous_snd.comp continuous_fst
def localStripData {a : ℝ} (b : ℝ) {cL cR : ℝ} (ha : 0 < a)
    (hcL : 0 < cL) (hcR : 0 < cR) {ε L}
    (scaleBounds : JetScaleBounds ε L)
    {U : Set S} (hU : IsOpen U) : StripData $ Lift S :=
  (logStripData b ha hcL hcR scaleBounds).on id {p | p.radialCoord ∈ Ioo a b ∧ p.slowPair ∈ U}
    ((isOpen_Ioo.preimage continuous_fst.fst).inter $ slowDomain_open hU) contDiffOn_id (fun _ hp ↦ hp.1)
/-- Radial support on each fiber, with endpoints allowed to vary with the slow coordinate. -/
abbrev SupportedBetween (lo hi : S → ℝ) (U : Set S) (f : Lift S → V) :=
  ∀ p, p.slowPair ∈ U → f p ≠ 0 → p.radialCoord ∈ Icc (lo p.slowPair) (hi p.slowPair)

theorem SupportedBetween.enlarge {f : Lift S → V} {lo hi lo' hi' : S → ℝ}
    (hf : SupportedBetween lo hi U f) (hl : ∀ x ∈ U, lo' x ≤ lo x)
    (hr : ∀ x ∈ U, hi x ≤ hi' x) : SupportedBetween lo' hi' U f := by
  grind

theorem SupportedBetween.mul_left {f} {lo hi : S → ℝ}
    (hf : SupportedBetween lo hi U f) (g : Lift S → ℝ) :
    SupportedBetween lo hi U (fun x ↦ g x * f x) := by grind

def PeriodicOn (U : Set S) (f : Lift S → ℝ) :=
  ∀ r s, s ∈ U → SmoothFourierData.UnitPeriodic (fun Y ↦ f ((r, s), Y))
def FiberGerm s (f g : Lift S → V) :=
  ∀ᶠ t in 𝓝 s, ∀ r Y, f ((r, t), Y) = g ((r, t), Y)
section
variable {s} {f g : Lift S → V}
theorem FiberGerm.eventuallyEq
  (h : FiberGerm s f g) r Y :
    GermEq ((r, s), Y) f g := by
  filter_upwards [continuousAt_fst.snd h]
  grind
theorem FiberGerm.jet_eq {p} (h : FiberGerm p.slowPair f g) j :
    iteratedFDeriv ℝ j f p = iteratedFDeriv ℝ j g p :=
  ((h.eventuallyEq _ _).iteratedFDeriv ℝ j).self_of_nhds
end
def localize (c : S → ℝ) (f : Lift S → V) p :=
  c p.slowPair • f p
theorem localize_smooth (hU : IsOpen U) {c} (hc : Sm c) (hcs : tsupport c ⊆ U) {f : Lift S → V} (hf : SmOn f (slowDomain U)) : Sm (localize c f) :=
  contDiff_iff_contDiffAt.2 fun p ↦ by
    by_cases hp : p ∈ tsupport (localize c f)
    exact hc.snd'.fst'.contDiffAt.smul $ hf.contDiffAt_open (slowDomain_open hU) $ hcs $ tsupport_comp_subset_preimage _ continuous_fst.snd $ tsupport_smul_subset_left _ _ hp
    exact contDiffAt_const.congr_of_eventuallyEq $ notMem_tsupport_iff_eventuallyEq.mp hp
section
variable {c : S → ℝ} (hcs : tsupport c ⊆ U)
include hcs
theorem localize_supported {f : Lift S → V}
    (hs : SupportedBetween (fun _ ↦ a) (fun _ ↦ b) U f) :
    RadiallySupported a b $ localize c f :=
  fun p hp ↦ hs p (hcs $ subset_closure $ left_ne_zero_of_smul hp) $ right_ne_zero_of_smul hp
theorem localize_periodic {f} (hp : PeriodicOn U f) :
    TorusPeriodicLift $ localize c f := by
  intro r s Y k
  simp [localize, or_iff_not_imp_right]
  exact fun hc ↦ hp r s (hcs $ subset_closure hc) Y k
end
section
variable [FiniteDimensional ℝ S] (hU : IsOpen U) {s} (hs : s ∈ U)
include hU hs
theorem exists_slow_cutoff :
    ∃ c : S → ℝ, Sm c ∧ tsupport c ⊆ U ∧ c =ᶠ[𝓝 s] fun _ ↦ 1 :=
  let ⟨_, hrho, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 $ hU.mem_nhds hs
  let c : ContDiffBump s := ⟨_, _, half_pos hrho, half_lt_self hrho⟩
  ⟨c, c.contDiff, c.tsupport_eq ▸ hball, c.eventuallyEq_one⟩

theorem exists_fiber_localization {f : Lift S → V} (hf : SmOn f (slowDomain U)) :
    ∃ c, Sm c ∧ tsupport c ⊆ U ∧
      Sm (localize c f) ∧ FiberGerm s (localize c f) f :=
  let ⟨c, hc, hcs, h1⟩ := exists_slow_cutoff hU hs
  ⟨c, hc, hcs, localize_smooth hU hc hcs hf, h1.mono fun _ _ ↦ by simp_all [localize]⟩
end
def freezeSlow s (f : Lift S → V) (p : Lift S) :=
  f ((p.radialCoord, s), p.torusCoord)

theorem SupportedBetween.freeze {lo hi : S → ℝ} {f : Lift S → V} {s}
    (hf : SupportedBetween lo hi U f) (hs : s ∈ U) :
    RadiallySupported (lo s) (hi s) (freezeSlow s f) :=
  fun _ ↦ hf _ hs
theorem transport_freeze M v (f : Lift S → V) p :
    pastIntegral M (0, v) (freezeSlow p.slowPair f) p = pastIntegral M (0, v) f p ∧
    totalIntegral M (0, v) (freezeSlow p.slowPair f) p = totalIntegral M (0, v) f p ∧
    futureIntegral M (0, v) (freezeSlow p.slowPair f) p = futureIntegral M (0, v) f p := by
  simp [pastIntegral, totalIntegral, shiftIntegral, futureIntegral, shift, freezeSlow, Prod.add_def]
variable {lo hi : S → ℝ} {f : Lift S → V}
theorem radialSupport_zero_germ
    {U} {lo hi : S → ℝ} (hU : IsOpen U)
    (hl : ContinuousOn lo U) (hr : ContinuousOn hi U)
    (hf : ∀ x, x.slowPair ∈ U → f x ≠ 0 → x.radialCoord ∈ Icc (lo x.slowPair) (hi x.slowPair))
    {x} (hx : x.slowPair ∈ U) (hs : x.radialCoord ∉ Icc (lo x.slowPair) (hi x.slowPair)) :
    f =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [(slowDomain_open hU).mem_nhds hx, (((hl.prodMk hr).continuousAt_open hU hx).comp' continuousAt_fst.snd).prodMk continuousAt_fst.fst $ ((isClosed_le continuous_fst.fst continuous_snd).inter $ isClosed_le continuous_snd continuous_fst.snd).compl_mem_nhds hs] with y hy hn
  exact of_not_not $ hn ∘ hf y hy

theorem SupportedBetween.freeze_jets
    (hs : SupportedBetween lo hi U f) (hU : IsOpen U) (hf : SmOn f (slowDomain U))
    (hlo : ContinuousOn lo U) (hhi : ContinuousOn hi U) {s} (hsU : s ∈ U) j :
    let J := freezeSlow s (jDeriv j f)
    Continuous J ∧ RadiallySupported (lo s) (hi s) J :=
  ⟨(ContinuousOn.continuousOn_iteratedFDeriv hf (slowDomain_open hU) $ nat_le_infty j).comp_continuous
    (by fun_prop) fun _ ↦ hsU, fun p hp ↦ of_not_not fun _ ↦ notMem_tsupport_iff_eventuallyEq.2 (radialSupport_zero_germ hU hlo hhi hs hsU ‹_›) $ support_iteratedFDeriv_subset j hp⟩
-- Apply the scalar log-weight estimate to the norm of the rescaled integrand.
-- The constant is consequently independent of the space of jets.
variable [CompleteSpace V]

theorem transportIntegrals_jet_bound_fiber {c e M A} (hce : c ≤ e) v
    {f : Lift S → V} (hf : Sm f) (hs : RadiallySupported c e f) {s j} {z}
    (hin : ∀ R ∈ Icc c e, ∀ Y, ‖iteratedFDeriv ℝ j f ((R, s), Y)‖ ≤ A) (hz : z.slowPair = s) :
    ‖iteratedFDeriv ℝ j (pastIntegral M (0, v) f) z‖ ≤ A * (e - c) ∧
      ‖iteratedFDeriv ℝ j (totalIntegral M (0, v) f) z‖ ≤ A * (e - c) := by
  subst s
  choose hc hs' using SupportedBetween.freeze_jets (fun p _ hp ↦ hs hp) isOpen_univ hf.contDiffOn continuousOn_const continuousOn_const trivial j
  simp only [(shift_jets hf hs).2, ← transport_freeze M v (jDeriv j f) z]
  use (norm_integral_le_integral_norm _).trans $ (setIntegral_le_integral
    (shifted_integrable hc hs' z).norm ?_).trans $
    (le_norm_self _).trans $ totalIntegral_norm_le hce hc.norm ((support_comp_subset norm_zero _).trans hs') ?_ z, totalIntegral_norm_le hce hc hs' ?_ z
  all_goals simp_all [freezeSlow, EventuallyLE]

theorem normalizeSource_jet_bound {c e d : ℝ}
    (hc : 0 < c) (hd : 0 < d) m :
    ∃ K, 0 ≤ K ∧ ∀ {f g : Lift S → V}, Sm g → ∀ {z : Lift S}, z.radialCoord ∈ Icc (c ^ d) (e ^ d) →
      FiberGerm z.slowPair g f →
      ∀ A, 0 ≤ A → (∀ i ≤ m, ‖jDeriv i f (liftChart (inverseChart d c) z)‖ ≤ A) →
      ∀ j ≤ m, ‖jDeriv j (normalizeSource d c g) z‖ ≤ K * A :=
  let ⟨KC, hKC, hbC⟩ := radial_comp_finiteJets_uniform
    _ _ (inverseChart_contDiff hc d) m
  have hM := sourceMultiplier_contDiff hc hd
  let ⟨B, hB, hb⟩ := UniformlyBoundedJets.bound (radial_jets (fun _ _ ↦ And.left) hM) m
  ⟨_, by positivity, @fun f g hg z hz he A hA hsource j hj ↦ mul_assoc _ KC A ▸ JetBounds.smul_jet_bound_at (by
        unfold SmAt
        fun_prop)
      (hg.comp $ liftChart_contDiff $ inverseChart_contDiff hc d).contDiffAt hj
      (hb () z hz)
      $ hbC g z hz hg.contDiffAt A hA fun i hi ↦
        congrArg norm (he.jet_eq (p := liftChart _ z) i) ▸ hsource i hi⟩

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
def FiberLocal
    (T : (Lift S → V) → Lift S → W) :=
  ∀ f g (s : S),
    (∀ r Y, f ((r, s), Y) = g ((r, s), Y)) →
    ∀ r Y, T f ((r, s), Y) = T g ((r, s), Y)
theorem FiberLocal.map {X} 
    (hA : FiberLocal A) (L : Lift S → W → X) :
    FiberLocal fun f z ↦ L z (A f z) :=
  (congrArg _ $ hA · · · · · ·)

variable {S V W : Type} in
theorem FiberLocal.freeze {T : (Lift S → V) → Lift S → W} (hT : FiberLocal T)
    f z : T (freezeSlow z.slowPair f) z = T f z :=
  hT _ f _ (by tauto) _ _

theorem FiberLocal.germ
    {T : (Lift S → V) → Lift S → W}
    (hT : FiberLocal T) {s} {f g}
    (he : FiberGerm s f g) : FiberGerm s (T f) $ T g :=
  he.mono $ hT f g

/-- The past and total readouts of one normalized source at the same chart point. -/
def normalizedTransport d a M (v : Plane) (f : Lift S → V) z :=
  let g := normalizeSource d a f
  let x := liftChart (powerChart d a) z
  (pastIntegral M ((0 : S), v) g x, totalIntegral M ((0 : S), v) g x)

theorem normalizedTransport_fiberLocal d a M v :
    FiberLocal (normalizedTransport (S := S) (V := V) d a M v) := by
  unfold FiberLocal normalizedTransport normalizeSource liftChart pastIntegral totalIntegral shiftIntegral
  aesop

theorem compactReadouts_fiberLocal d M (lo hi : S → ℝ) v :
    FiberLocal fun (f : Lift S → ℝ) z ↦
      (physicalCompact d (lo z.slowPair) (hi z.slowPair) M (0, v) f z,
       physicalAlias d (lo z.slowPair) (hi z.slowPair) M (0, v) f z) := by
  intro _ _ _ he
  simp [physicalCompact, physicalAlias, compactIntegral, pullback, normalizeSource, liftChart, pastIntegral, totalIntegral, shiftIntegral, he]

theorem liftedTorusAverage_fiberLocal :
    FiberLocal (S := S) liftedTorusAverage :=
  fun _ _ _ he r _ ↦ torusAverage_congr_slice $ he r
theorem liftedPressureMass_fiberLocal :
    FiberLocal (S := S) liftedPressureMass :=
  fun _ _ _ he _ _ ↦ integral_congr_ae $ .of_forall (torusAverage_congr_slice $ he ·)
theorem centered_fiberLocal : FiberLocal (S := S) centered := by
  intro _ _ _ he r
  simp [centered, he, torusAverage_congr_slice (he r)]
open JetBounds ContinuousLinearMap ParametricTorusInverse TorusAverages in
theorem liftedTorusAverage_jet_bound {f : Lift S → ℝ}
    (hf : Sm f) j p C
    (hb : ∀ Y, ‖iteratedFDeriv ℝ j f (torusFiber p Y)‖ ≤ C) :
    ‖iteratedFDeriv ℝ j (liftedTorusAverage f) p‖ ≤ C := by
  apply (precomp_contraction_at _ _ (torusAverage_contDiff hf).contDiffAt).trans
  rw [jDeriv, show torusAverage f = fun x ↦ squareAverage fun Y ↦ f $ parameterInclusion x + torusInclusion Y by
      ext
      simp
      rfl, ← (squareAverage_taylor parameterInclusion torusInclusion hf).eq_iteratedFDeriv $ nat_le_infty j]
  apply (norm_integral_le_of_norm_le_const $ .of_forall fun Y ↦
        le_trans (affine_contraction_at parameterInclusion _ (norm_inl_le_one ..) hf.contDiffAt) $
          by simpa using hb Y).trans_eq
  all_goals simp
section
variable [FiniteDimensional ℝ S]
theorem FiberLocal.contDiffOn_of_local {T : (Lift S → V) → Lift S → W} (hT : FiberLocal T) {P : (Lift S → V) → Prop}
    (hTs : ∀ f, Sm f → P f → Sm (T f))
    {U} (hU : IsOpen U) {f}
    (hf : SmOn f $ slowDomain U) (hloc : ∀ {c : S → ℝ}, tsupport c ⊆ U → P (localize c f)) :
    SmOn (T f) (slowDomain U) := fun _ hp ↦
  let ⟨_, _, hcs, hcf, he⟩ := exists_fiber_localization hU hp hf
  ((hTs _ hcf $ hloc hcs).contDiffAt.congr_of_eventuallyEq
    ((hT.germ he).eventuallyEq _ _).symm).contDiffWithinAt
/-- Transfer finite prefixes through an operator that respects slow germs. -/
theorem FiberLocal.jets {ι} [CompleteSpace W] {T : (Lift S → V) → Lift S → W}
    (hT : FiberLocal T) {P : (Lift S → V) → Prop}
    {C} {w} {loss : Nseq}
    {f : ι → Lift S → V} {U} {d} (R : Lift S → Set (Lift S))
    (hf : WeightedJets C w loss f) (hU : IsOpen U)
    (hs : ∀ i, SmOn (f i) (slowDomain U)) (hdom : ∀ i, C.carrier i ⊆ slowDomain U)
    (hloc : ∀ i c, tsupport c ⊆ U → P (localize c (f i)))
    (hTs : ∀ g, Sm g → P g → Sm (T g))
    (hK : ∀ m, ∃ K ≥ 0, ∀ g, Sm g → P g → ∀ p A, 0 ≤ A →
      JetBounds.FiniteJetBound (m + d) g (R p) A → ∀ j ≤ m, ‖jDeriv j (T g) p‖ ≤ K * A)
    (hR : ∀ p q, q ∈ R p → q.slowPair = p.slowPair)
    (hfiber : ∀ i p, p ∈ C.carrier i → ∀ q ∈ R p,
      q ∈ C.carrier i ∧ C.growth i q = C.growth i p ∧ w i q = w i p) :
    WeightedJets C w (fun m ↦ loss (m + d)) (T ∘ f) := by
  use hf.weight_nonneg, fun i p hp ↦ (hT.contDiffOn_of_local hTs hU (hs i) $ hloc i _).contDiffAt_open
      (slowDomain_open hU) $ hdom i hp
  intro m
  choose K hK0 hK using hK m
  choose A hA k hb using hf.bounds $ m + d
  use K * A, by positivity, k
  intro i p hp
  rcases exists_fiber_localization hU (hdom i hp) $ hs i with ⟨c, _, hc, hg, he⟩
  simpa [← (hT.germ he).jet_eq, mul_assoc] using hK _ hg (hloc i c hc) p _ ((norm_nonneg _).trans $ hb i p hp 0 zero_le) fun q hq ↦ by
    have := hfiber i p hp q hq
    simpa [*, (hR p q hq ▸ he).jet_eq] using hb i q this.1
variable {T : (Lift S → V) → Lift S → W} (hT : FiberLocal T)
include hT in
theorem FiberLocal.contDiffOn (hTs : ∀ f, Sm f → Sm (T f))
    {U} (hU : IsOpen U) {f}
    (hf : SmOn f $ slowDomain U) :
    SmOn (T f) (slowDomain U) :=
  hT.contDiffOn_of_local (fun _ ↦ flip id) hU hf fun _ ↦ hTs _
variable (hU : IsOpen U) {f : Lift S → ℝ} (hf : SmOn f (slowDomain U))
include hU hf
theorem liftedTorusAverage_contDiffOn :
    SmOn (liftedTorusAverage f) (slowDomain U) :=
  liftedTorusAverage_fiberLocal.contDiffOn (fun _ ↦ liftedTorusAverage_contDiff) hU hf
end
def localSlowStripData {U : Set S} (hU : IsOpen U)
    {ε L} (scaleBounds : JetScaleBounds ε L)
  :=
  (slowStripData scaleBounds).on id U hU contDiffOn_id (fun _ _ ↦ trivial)
open SmoothFamilyTorusInverse UniformFourierAlias in
theorem temporalInverse_fiberLocal [FiniteDimensional ℝ S] : FiberLocal (S := S) temporalInverse := by
  unfold FiberLocal temporalInverse inverse coefficient slice complexify
  aesop
end PhysicalMeanDomain
-- === NavierStokes.HarmonicResidual ===
namespace HarmonicResidual
open HarmonicCalculus Complex ContDiffOn Finsupp
variable {N : ℕ} {p : D × ℝ} {V : D → D} {E} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set D}
section
variable (D : Type)
abbrev Coefficients := HarmonicFields.Coefficients D
abbrev VectorCoefficients := Fin 3 → Coefficients D
end
def liftDirection (V : D → D) (p : D × ℝ) : D × ℝ := (V p.1, 0)
def angularDirection (_p : D × ℝ) : D × ℝ := (0, 1)

theorem along_fst V {f : D → E} (hf : DfAt f p.1) :
    along (liftDirection V) (f ·.1) p = along V f p.1 := by
  unfold along liftDirection
  simp [fderiv_fun_comp _ hf, fderiv_fst]

theorem along_angular_fst {f : D → E} (hf : DfAt f p.1) :
    along angularDirection (f ·.1) p = 0 := by
  unfold along angularDirection
  simp [fderiv_fun_comp _ hf, fderiv_fst]

variable (U : Set D) in
def SmoothCoefficients (c : Coefficients D) : Prop :=
  ∀ j, SmOn (c j) U
theorem SmoothCoefficients.add {c d}
    (hc : SmoothCoefficients U c) (hd : SmoothCoefficients U d) : SmoothCoefficients U (c + d) :=
  fun j ↦ (hc j).add $ hd j
section
variable {c d} (hc : SmoothCoefficients U c) (hd : SmoothCoefficients U d)
include hc hd
theorem SmoothCoefficients.sub : SmoothCoefficients U (c - d) :=
  fun j ↦ (hc j).sub $ hd j
theorem SmoothCoefficients.mul : SmoothCoefficients U (c * d) :=
  fun j ↦ funext (convolution_apply c d j) ▸ sum fun i _ ↦ (hc i).mul $ hd _
end
theorem smoothCoefficients_constant {f}
    (hf : SmOn f U) : SmoothCoefficients U $ constantCoefficient f :=
  fun j ↦ by by_cases j = 0 <;> simp_all [constantCoefficient]; exact contDiffOn_const
variable {c : Coefficients D}
theorem SmoothCoefficients.differentiate (hU : IsOpen U)
    {V Φ} (hV : SmOn V U) (hPhiq : SmOn Φ U)
    k (hc : SmoothCoefficients U c) :
    SmoothCoefficients U (differentiate V k Φ c) :=
  fun j ↦ by apply_rules [ContDiffOn.add, ContDiffOn.mul, contDiffOn_along, contDiffOn_const, ofRealCLM.contDiff.comp_contDiffOn]
theorem SmoothCoefficients.angular
    (hc : SmoothCoefficients U c) kp : SmoothCoefficients U (angularDifferentiate kp c) :=
  (contDiffOn_const.mul $ hc ·)
@[simp] theorem field_add c d k (Φ : D → ℝ) kp p :
    field (c + d) k Φ kp p = field c k Φ kp p + field d k Φ kp p :=
  map_add (evaluateHom _ _) ..
@[simp] theorem field_zero k Φ kp p :
    field (0 : Coefficients D) k Φ kp p = 0 := rfl
@[simp] theorem field_sub c d k (Φ : D → ℝ) kp p :
    field (c - d) k Φ kp p = field c k Φ kp p - field d k Φ kp p := map_sub (evaluateHom _ _) ..
@[simp] theorem field_constant f k (Φ : D → ℝ) kp p :
    field (constantCoefficient f) k Φ kp p = f p.1 := by
  erw [field, evaluate_single]
  simp
section
theorem field_smoothOn {c} (hc : SmoothCoefficients U c)
    {Φ} (hPhiq : SmOn Φ U) k kp :
    SmOn (field c k Φ kp) (liftDomain U) :=
  sum fun j _ ↦ ((hc j).comp contDiffOn_fst Subset.rfl).mul $ (PhysicalGraphBounds.character_smooth _).comp_contDiffOn $
    (contDiffOn_const.mul $ hPhiq.comp contDiffOn_fst Subset.rfl).add $ contDiffOn_const.mul contDiffOn_snd
variable (hU : IsOpen U) {c : Coefficients D} (hc : SmoothCoefficients U c)
include hU hc
variable {Φ : D → ℝ} (hPhiq : SmOn Φ U)
include hPhiq
theorem field_differentiate V k kp (hp : p ∈ liftDomain U) :
    field (differentiate V k Φ c) k Φ kp p = along (liftDirection V) (field c k Φ kp) p := by
  rcases p with ⟨x, θ⟩
  rw [field, evaluate_over _ c.support, ← show along V (fun y ↦ field c k Φ kp (y, θ)) x = along (liftDirection V) (field c k Φ kp) (x, θ) from
    DFunLike.congr_fun (((field_smoothOn hc hPhiq k kp).contDiffAt_open (liftDomain_open hU) hp).diffAt.hasFDerivAt.comp x
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) x θ)).fderiv _]
  simp only [field_expansion, character_eq_carrier, ← mode.eq_1]
  unfold along rDeriv
  have hm (j : ℤ) := ((contDiffOn_mode (k * j) hPhiq $ hc j).contDiffAt_open hU hp).diffAt
  rw [fderiv_fun_sum fun _ _ ↦ (hm _).mul_const _]
  simp [character_phase_add, character_int_mul, character_eq_carrier, fderiv_mul_const $ hm _, ← along.eq_1, along_mode, (hPhiq.contDiffAt_open hU hp).diffAt, ((hc _).contDiffAt_open hU hp).diffAt, derivativeCoefficient]
  ac_rfl
  simp [Coefficients.support, differentiate]
open Classical in
theorem field_angularDifferentiate k kp (hp : p ∈ liftDomain U) :
    field (angularDifferentiate kp c) k Φ kp p = along angularDirection (field c k Φ kp) p := by
  apply HasDerivAt.unique _ $ ((field_smoothOn hc hPhiq k kp).contDiffAt_open (liftDomain_open hU) hp).diffAt.hasFDerivAt.comp_hasDerivAt _ $ (hasFDerivAt_prodMk_right p.1 p.2).hasDerivAt
  convert! HasDerivAt.fun_sum fun j _ ↦ (PhysicalGraphBounds.character_hasDerivAt
    (j * kp : ℤ) p.2).const_mul $ c j p.1 * character j (k * Φ p.1) using 2
  exact field_expansion ..
  rw [field, evaluate_over _ c.support (mem_of_mem_filter ·)]
  simp [phaseFactor, character_phase_add, character_int_mul, character]
  ac_rfl
end
structure Frame (D : Type) where
  radius : D → ℝ
  radial : D → D
  axial : D → D
  time : D → D
  viscosity : ℝ
def vectorField (a : VectorCoefficients D) (k : ℝ) (Φ : D → ℝ)
    (kp : ℤ) (p : D × ℝ) : ComplexVector := fun i ↦ field (a i) k Φ kp p
section
variable (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
def scalarLaplacian
    (c : Coefficients D) : Coefficients D :=
  differentiate g.radial k Φ (differentiate g.radial k Φ c) +
    constantCoefficient (fun x ↦ ((g.radius x)⁻¹ : ℝ) : D → ℂ) * differentiate g.radial k Φ c +
    constantCoefficient (fun x ↦ ((g.radius x ^ 2)⁻¹ : ℝ) : D → ℂ) *
      angularDifferentiate kp (angularDifferentiate kp c) +
    differentiate g.axial k Φ (differentiate g.axial k Φ c)
def vectorLaplacian
    (a : VectorCoefficients D) : VectorCoefficients D := fun i ↦
  scalarLaplacian g k Φ kp (a i) +
    constantCoefficient (fun x ↦ ((g.radius x ^ 2)⁻¹ : ℝ) : D → ℂ) *
      (constantCoefficient (fun _ ↦ 2) * angularGenerator (angularDifferentiate kp $ a ·) i +
        angularGenerator (angularGenerator a) i)
def transport
    (a b : VectorCoefficients D) : VectorCoefficients D := fun i ↦
  a 0 * differentiate g.radial k Φ (b i) +
    (a 1 * constantCoefficient (fun x ↦ (g.radius x : ℂ)⁻¹)) *
      (angularDifferentiate kp (b i) + angularGenerator b i) +
    a 2 * differentiate g.axial k Φ (b i)
def gradient
    (p : Coefficients D) : VectorCoefficients D :=
  ![differentiate g.radial k Φ p,
    constantCoefficient (fun x ↦ ((g.radius x)⁻¹ : ℝ) : D → ℂ) * angularDifferentiate kp p,
    differentiate g.axial k Φ p]
section
variable (B a : VectorCoefficients D) (p : Coefficients D)
def linearResidual
    : VectorCoefficients D := fun i ↦
  differentiate g.time k Φ (a i) + transport g k Φ kp B a i + transport g k Φ kp a B i +
    gradient g k Φ kp p i -
    constantCoefficient (fun _ ↦ (g.viscosity : ℂ)) * vectorLaplacian g k Φ kp a i
def nonlinearResidual
    : VectorCoefficients D := fun i ↦
  linearResidual g k Φ kp B a p i + transport g k Φ kp a a i
end
end
section
variable (hU : IsOpen U) (g : Frame D) (hr : SmOn g.radial U) (hz : SmOn g.axial U) {B a : VectorCoefficients D} (hB : ∀ i, SmoothCoefficients U (B i)) (ha : ∀ i, SmoothCoefficients U (a i)) {c : Coefficients D} (hc : SmoothCoefficients U c)
include hU hr hz hB ha hc
theorem field_linearResidual
    {Φ} (hPhiq : SmOn Φ U) k kp
 (hp : p ∈ liftDomain U) :
    vectorField (linearResidual g k Φ kp B a c) k Φ kp p =
      LinearWaveResidual.linearResidual g.viscosity (g.radius ·.1)
        (liftDirection g.radial) angularDirection (liftDirection g.axial)
        (liftDirection g.time) (vectorField B k Φ kp) (vectorField a k Φ kp)
        (field c k Φ kp) p := by
  unfold linearResidual LinearWaveResidual.linearResidual transport LinearWaveResidual.transport gradient LinearWaveResidual.gradient vectorLaplacian cylindricalVectorLaplacian scalarLaplacian cylindricalLaplacian angularGenerator
  funext i
  fin_cases i
  all_goals simp_all [vectorField, field_mul, ← zero_sub, field_differentiate hU, field_angularDifferentiate hU, mul_add, div_eq_mul_inv, SmoothCoefficients.differentiate, SmoothCoefficients.angular, along_congr (liftDomain_open hU) fun _ ↦ field_differentiate hU _ hPhiq _ k kp, along_congr (liftDomain_open hU) fun _ ↦ field_angularDifferentiate hU _ hPhiq k kp]
end
theorem band_zero N : BandLimited (0 : Coefficients D) N := by
  simp [BandLimited]
section
omit [NormedAddCommGroup D] in
theorem band_sub {d} (hc : BandLimited c N) (hd : BandLimited d N) : BandLimited (c - d) N := by
  intro j hj
  have := support_sub hj
  aesop
/-- The cylindrical residual preserves any graded class closed under its
derivatives and scalar coefficients. The grade is the harmonic bandwidth. -/
structure Frame.CoefficientRules (g : Frame D) (k : ℝ) (Φ : D → ℝ) (kp : ℤ)
    (P : ℕ → Coefficients D → Prop) : Prop where
  zero : ∀ n, P n 0
  mono : ∀ {n m a}, n ≤ m → P n a → P m a
  add : ∀ {n a b}, P n a → P n b → P n (a + b)
  sub : ∀ {n a b}, P n a → P n b → P n (a - b)
  mul : ∀ {n m a b}, P n a → P m b → P (n + m) (a * b)
  radial : ∀ {n a}, P n a → P n (differentiate g.radial k Φ a)
  axial : ∀ {n a}, P n a → P n (differentiate g.axial k Φ a)
  time : ∀ {n a}, P n a → P n (differentiate g.time k Φ a)
  angular : ∀ {n a}, P n a → P n (angularDifferentiate kp a)
  radius : P 0 (constantCoefficient fun x ↦ ((g.radius x)⁻¹ : ℝ))
  scalar : ∀ c : ℂ, P 0 (constantCoefficient fun _ ↦ c)

theorem Frame.CoefficientRules.nonlinear {g k Φ kp P} (H : Frame.CoefficientRules g k Φ kp P)
    {B a} {p : Coefficients D} {N}
    (hB : ∀ i, P 0 (B i)) (ha : ∀ i, P N (a i)) (hp : P N p) i :
    P (N + N) (nonlinearResidual g k Φ kp B a p i) := by
  rcases id H with ⟨_, -⟩
  have := (@H.sub · 0)
  have := @H.mul 0
  have := (@H.mul · 0)
  have := H.mul H.radius H.radius
  unfold nonlinearResidual linearResidual vectorLaplacian scalarLaplacian transport gradient angularGenerator
  fin_cases i
  all_goals simp [constantCoefficient, ← map_mul, sq, Pi.mul_def] at *
  all_goals solve_by_elim (maxDepth := 500) (transparency := .reducible) [H.mono le_self_add]

open Classical BandLimited Frame.CoefficientRules in
theorem band_nonlinearResidual g k {c : Coefficients D} {a B} {N}
    Φ kp (hB : ∀ i, BandLimited (B i) 0) (ha : ∀ i, BandLimited (a i) N) (hc : BandLimited c N) :
    ∀ i, BandLimited (nonlinearResidual g k Φ kp B a c i) (N + N) := by
  apply nonlinear (P := flip BandLimited) ⟨band_zero, flip mono, add, band_sub, mul, _, _, _, _, band_constantCoefficient _, fun _ ↦ band_constantCoefficient _⟩ hB ha hc
  all_goals exact (· · ∘ mem_of_mem_filter _)

def realCoefficients (c : Coefficients D) : Coefficients D :=
  constantCoefficient (fun _ ↦ 2⁻¹) * (c + conjugateReverse c)
omit [NormedAddCommGroup D] in
@[simp] theorem realCoefficients_apply c j (x : D) :
    realCoefficients c j x = 2⁻¹ * (c j x + conj (c (-j) x)) :=
  congr_fun (AddMonoidAlgebra.coeff_single_zero_mul ..) x
theorem field_realCoefficients c k (Φ : D → ℝ)
    kp p :
    field (realCoefficients c) k Φ kp p = ((field c k Φ kp p).re : ℂ) := by
  simp [realCoefficients, field_mul, re_eq_add_conj]
  unfold field evaluate conjugateReverse Coefficients.sum character PhysicalGraphBounds.character phaseFactor
  simp [sum_mapRange_index, map_finsuppSum, ← exp_conj]
  ring
theorem band_realCoefficients {c : Coefficients D} (hc : BandLimited c N) :
    BandLimited (realCoefficients c) N :=
  zero_add N ▸ (band_constantCoefficient _).mul $ hc.add hc.conjugateReverse
variable (hc : SmoothCoefficients U c)
include hc
theorem SmoothCoefficients.conjugateReverse : SmoothCoefficients U $ conjugateReverse c :=
  fun j ↦ conjCLE.contDiff.comp_contDiffOn $ hc (-j)
theorem SmoothCoefficients.realCoefficients : SmoothCoefficients U $ realCoefficients c :=
  (smoothCoefficients_constant contDiffOn_const).mul $ hc.add hc.conjugateReverse
end
def extract (f : D × ℝ → ℂ) k Φ kp j
    x :=
  angularMean fun θ ↦ f (x, θ) *
    field (AddMonoidAlgebra.single (-j) fun _ ↦ 1) k Φ kp (x, θ)
section
variable (c : Coefficients D)
theorem extract_field k Φ
    {kp} (hkp : kp ≠ 0) j x :
    extract (field c k Φ kp) k Φ kp j x = c j x := by
  simp_rw [extract, ← field_mul, angularMean_field _ _ _ hkp, AddMonoidAlgebra.coeff_mul_single_apply]
  simp
def nonconstant : Coefficients D := c.erase 0
end
theorem nonconstant_eq_sub (c : Coefficients D) :
    nonconstant c = c - constantCoefficient (c 0) :=
  eq_sub_of_add_eq $ c.erase_add_single 0
theorem SmoothCoefficients.nonconstant {U : Set D} {c}
    (hc : SmoothCoefficients U c) : SmoothCoefficients U $ nonconstant c :=
  nonconstant_eq_sub c ▸ hc.sub $ smoothCoefficients_constant $ hc 0
namespace Actual
variable {K} [NormedField K] [NormedAlgebra ℝ K] {U : Set D}
theorem linearResidual_sum {ι} {s : Finset ι} (hU : IsOpen U)
    ε R {Vr Vth Vz} Vt
    (hr : SmOn Vr U) (hth : SmOn Vth U) (hz : SmOn Vz U)
    B {u : ι → D → Fin 3 → K} {p : ι → D → K}
    (hu : ∀ l ∈ s, ∀ i, SmOn (u l · i) U)
    (hp : ∀ l ∈ s, SmOn (p l) U) {x} (hx : x ∈ U) :
    LinearWaveResidual.linearResidual ε R Vr Vth Vz Vt B (∑ l ∈ s, u l) (∑ l ∈ s, p l) x =
      ∑ l ∈ s, LinearWaveResidual.linearResidual ε R Vr Vth Vz Vt B (u l) (p l) x := by
  have dir {f : ι → D → K} (hf : ∀ l ∈ s, SmOn (f l) U) {V} y (hy : y ∈ U) : along V (∑ l ∈ s, f l ·) y = ∑ l ∈ s, along V (f l) y := by
    simp [along, fderiv_fun_sum fun l hl ↦ ((hf l hl).contDiffAt_open hU hy).diffAt]
  unfold LinearWaveResidual.linearResidual LinearWaveResidual.transport LinearWaveResidual.gradient cylindricalVectorLaplacian cylindricalLaplacian angularGenerator
  funext i
  fin_cases i
  all_goals simp [dir (hu · · _), along_congr hU (dir (hu · · _)), dir (contDiffOn_along hU _ $ hu · · _), *, dir hp, sum_fn, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum,
    ← sum_neg_distrib, ← sum_add_distrib]

abbrev nonlinearResidual {K} [NormedDivisionRing K] [NormedAlgebra ℝ K] :=
  @LinearWaveResidual.nonlinearResidual D _ _ K _ _
theorem nonlinearResidual_mean_add {K} [NormedField K] [NormedAlgebra ℝ K] (hU : IsOpen U)
    ε R {Vr Vth Vz} Vt
    (hr : SmOn Vr U) (hth : SmOn Vth U) (hz : SmOn Vz U)
    B M a (p q : D → K)
    (hB : ∀ i, SmOn (B · i) U)
    (hM : ∀ i, SmOn (M · i) U)
    (ha : ∀ i, SmOn (a · i) U)
    (hp : SmOn p U) (hq : SmOn q U)
    {x} (hx : x ∈ U) :
    nonlinearResidual ε R Vr Vth Vz Vt B (M + a) (p + q) x =
      nonlinearResidual ε R Vr Vth Vz Vt B M p x +
      nonlinearResidual ε R Vr Vth Vz Vt (B + M) a q x := by

  have d {f : D → K} (hf : SmOn f U) := (hf.contDiffAt_open hU hx).diffAt
  have := linearResidual_sum (s := univ) hU ε R Vt hr hth hz B
    (u := ![M, a]) (p := ![p, q]) ?_ ?_ hx
  funext i
  fin_cases i <;>
    simp_all [LinearWaveResidual.nonlinearResidual, LinearWaveResidual.linearResidual, LinearWaveResidual.transport, angularGenerator,
      along_add] <;> ring
  all_goals simp_all
end Actual
structure Frame.Regular (g : Frame D) (U : Set D) : Prop where
  radius : SmOn g.radius U
  radius_ne : ∀ x ∈ U, g.radius x ≠ 0
  radial : SmOn g.radial U
  axial : SmOn g.axial U
  time : SmOn g.time U
theorem liftDirection_smooth {U} (hV : SmOn V U) :
    SmOn (liftDirection V) $ liftDomain U :=
  (hV.comp contDiffOn_fst Subset.rfl).prodMk contDiffOn_const
def constantVector (a : D → ComplexVector) : VectorCoefficients D :=
  fun i ↦ constantCoefficient (a · i)
def realAngularMean (f : Rfn) :=
  (∫ θ in 0..period, f θ) / period
theorem realAngularMean_add {f g} (hf : Continuous f) (hg : Continuous g) :
    realAngularMean (fun θ ↦ f θ + g θ) = realAngularMean f + realAngularMean g :=
  SmoothLoop.angularMean_add _ _ hf hg
theorem realAngularMean_sum {ι} {s} {f : ι → Rfn} (hf : ∀ l ∈ s, Continuous $ f l) :
    realAngularMean (fun θ ↦ ∑ l ∈ s, f l θ) = ∑ l ∈ s, realAngularMean (f l) :=
  PartitionedCovariance.angularMean_sum s f hf
theorem realAngularMean_field c k (Φ : D → ℝ)
    {kp} (hkp : kp ≠ 0) x :
    realAngularMean (fun θ ↦ (field c k Φ kp (x, θ)).re) = (c 0 x).re := by
  have := reCLM.intervalIntegral_comp_comm (μ := volume)
    $ (field_angular_continuous c k Φ kp x).intervalIntegrable 0 period
  simp_all [realAngularMean, ← angularMean_field c k Φ hkp x, angularMean, inv_mul_eq_div]
section
abbrev BlockCoefficients D := ℕ → VectorCoefficients D
end
end HarmonicResidual
end
end
end NavierStokes
