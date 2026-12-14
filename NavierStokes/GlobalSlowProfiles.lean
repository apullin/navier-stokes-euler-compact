import NavierStokes.PhaseJetBounds
import PDE.Evolution.VolterraRegularity
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.Conformal

/-!
# Global slow profiles

The holomorphic Volterra solver for the six-component axis system, slow divergence, the
positive-order axis system and its solution, the slow recursion hierarchy, leading stresses,
positive-order moments, stress support, residual matching, and the global slow-profile scheme.
-/

noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter MeasureTheory Set CauchyRestriction CompactSmoothFamily Complex Metric Real ContinuousMap intervalIntegral Filter.EventuallyEq
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace VolterraCore
open Nat
abbrev Vec := Fin 6 → ℂ
abbrev Field := ℝ → ℂ → Vec
abbrev Coeff := ℝ → ℂ → Matrix (Fin 6) (Fin 6) ℂ
def exponent : Fin 6 → ℕ := ![0, 0, 2, 0, 3, 1]
def paritySign (i : Fin 6) : ℂ := if i.val < 4 then 1 else -1
open ContinuousLinearMap in
def parityVec : Vec →L[ℂ] Vec :=
  pi fun i ↦ paritySign i • proj i
@[simp] theorem parityVec_apply v i : parityVec v i = paritySign i * v i := rfl

section
variable (c : ℕ) (A : Coeff) (F : Field) (f : ℝ → E) (ξ : ℝ)
def parameterDeriv : Field := fun r z i ↦ deriv (F r · i) z
def matrixAction : Field := fun r z ↦ (A r z).mulVec $ F r z
def radialInverse : Field := fun r z i ↦ regularPrimitive (exponent i) (F · z i) r
end
def equationRHS (A0q A1q : Coeff) (f W : Field) : Field :=
  fun r z ↦ f r z + (matrixAction A0q W r z + matrixAction A1q (parameterDeriv W) r z)

variable (R : ℝ)
abbrev SymInt := ↥(Icc (-R) R)
abbrev Path := C(SymInt R, Vec)
abbrev CoeffPath := C(SymInt R, Vec →L[ℂ] Vec)
variable {R}
@[simps]
def negSym : C(SymInt R, SymInt R) :=
  ⟨fun r ↦ ⟨-r, by grind [r.2]⟩, by fun_prop⟩
def scaleSym (t : ℝ) (r : SymInt R) : SymInt R :=
  let q := projIcc 0 1 zero_le_one t
  ⟨q * r, (convex_Icc _ _).smul_mem_of_zero_mem (by grind [r.2]) r.2 q.2⟩
theorem scaleSym_val (ht : t ∈ Icc 0 1) : scaleSym t r = t * r := by
  simp_all [scaleSym, projIcc_of_mem]

section
variable (f : Path R)
def pathInverseVal : Path R :=
  ⟨fun r i ↦ (r : ℝ) • ∫ t in 0..1, t ^ exponent i • f (scaleSym t r) i, by
    dsimp [scaleSym]
    fun_prop⟩

def PathBound B k :=
  ∀ r, ‖f r‖ ≤ B * (abs ↑r ^ k / k !)
end

theorem pathInverseVal_pathBound
    (hf : PathBound f B k) : PathBound (pathInverseVal f) B $ k + 1 := by
  intro r
  simp only [pi_norm_le_iff_of_nonempty, pathInverseVal, coe_mk, norm_smul, norm_eq_abs]
  intro i
  calc _ ≤ abs ↑r * ∫ t in 0..1, B * abs ↑r ^ k / k ! * t ^ k := by
        gcongr
        refine norm_integral_le_of_norm_le zero_le_one (ae_of_all _ ?_) ?_
        intro t ht
        have ht' := Ioc_subset_Icc_self ht
        grw [norm_smul_of_nonneg $ pow_nonneg ht'.1 _, pow_le_one₀ ht'.1 ht'.2, one_mul, norm_le_pi_norm _ i, hf _, scaleSym_val ht', abs_mul, abs_of_nonneg ht'.1]
        ring_nf
        rfl
        apply Continuous.intervalIntegrable
        fun_prop
    _ = _ := by
        simp [integral_pow, factorial_succ, pow_succ]
        field_simp

variable (hR : 0 ≤ R)
def pathInverse : Path R →L[ℂ] Path R :=
  LinearMap.mkContinuous
    ⟨⟨pathInverseVal, fun f g ↦ by
        ext
        unfold pathInverseVal scaleSym
        simp
        rw [intervalIntegral.integral_add, mul_add]
        all_goals
          apply Continuous.intervalIntegrable
          fun_prop⟩, fun a f ↦ by
        ext
        simp [pathInverseVal, mul_left_comm]⟩
    R fun f ↦ (norm_le _ $ by positivity).mpr fun r ↦
      (pathInverseVal_pathBound (k := 0) (fun s ↦ by simpa using norm_coe_le_norm f s) r).trans $ by
        simp
        nlinarith [norm_nonneg f, abs_le.mpr r.2]

def coeffActLinear : CoeffPath R →ₗ[ℂ] Path R →ₗ[ℂ] Path R :=
  ⟨⟨fun A ↦ ⟨⟨fun f ↦ ⟨fun r ↦ A r $ f r, by fun_prop⟩, by aesop⟩, by aesop⟩, by aesop⟩, by aesop⟩

def coeffAct : CoeffPath R →L[ℂ] Path R →L[ℂ] Path R :=
  coeffActLinear.mkContinuous₂ (𝕜 := ℂ) (E := CoeffPath R) 1 fun A f ↦ (norm_le _ $ by positivity).mpr fun r ↦
      ((A r).le_opNorm $ f r).trans $ by
        rw [one_mul]
        gcongr
        all_goals apply norm_coe_le_norm

theorem coeffAct_pathBound
    (hA : norm A ≤ M) (hf : PathBound f B k) : PathBound (pathInverseVal $ coeffAct A f) (M * B) $ k + 1 :=
  pathInverseVal_pathBound fun r ↦ ((A r).le_opNorm $ f r).trans $ by
    rw [mul_assoc]
    gcongr
    all_goals linarith [norm_nonneg A, norm_coe_le_norm A r, hf r]

variable {U} (A0 A1 : ℂ → CoeffPath R) (f G : ℂ → Path R) (z : ℂ)
def step0 := pathInverse hR $ coeffAct (A0 z) $ G z
def step1 := pathInverse hR $ coeffAct (A1 z) $ deriv G z
def iterP (F0 : ℂ → Path R) : ℕ → ℂ → Path R
  | 0 => F0
  | 1 => step0 hR A0 F0
  | k + 2 => fun z ↦ step0 hR A0 (iterP F0 $ k + 1) z + step0 hR A0 (step1 hR A1 $ iterP F0 k) z
def seriesP :=
  ∑' k, iterP hR A0 A1 (pathInverse hR $ f ·) k z
def integralSolution :=
  seriesP hR A0 A1 f z + step1 hR A1 (seriesP hR A0 A1 f) z
variable {A0 A1 f G}
attribute [local simp] iterP step0 step1

theorem step0_holomorphic
    (hA0 : DifferentiableOn ℂ A0 U) (hG : DifferentiableOn ℂ G U) : DifferentiableOn ℂ (step0 hR A0 G) U :=
  (pathInverse hR).differentiable.comp_differentiableOn $ ((ContinuousLinearMap.differentiable (F := Path R →L[ℂ] Path R) coeffAct).comp_differentiableOn hA0).clm_apply hG

theorem symDefect_deriv {L : _ →L[ℂ] Path R} (hG : ∀ z, L (G z) = 0) z :
    L (deriv G z) = 0 :=
  closure_minimal (Submodule.span_le.2 $ by simpa [range_subset_iff]) L.isClosed_ker $ range_deriv_subset_closure_span_image G dense_univ ⟨z, rfl⟩

def symDefect := compCLM ℂ Vec negSym - parityVec.compLeftContinuous ℂ (SymInt R)

def CoeffParity (A : CoeffPath R) :=
  ∀ r v, A (negSym r) (parityVec v) = -parityVec (A r v)

theorem symDefect_pathInverse (hg : ∀ r, g (negSym r) = -parityVec (g r)) : symDefect (pathInverse hR g) = 0 := by
  ext r i
  unfold symDefect pathInverse pathInverseVal
  simp [hg, show ∀ t, scaleSym t (negSym r) = negSym (scaleSym t r) from fun t ↦ Subtype.ext $ mul_neg _ _, ← intervalIntegral.integral_const_mul, mul_left_comm, AddMonoidHom.compLeftContinuous]

theorem integralSolution_parity (hp0 : ∀ z, CoeffParity $ A0 z) (hp1 : ∀ z, CoeffParity $ A1 z)
    (hpf : ∀ z r, f z (negSym r) = -parityVec (f z r)) z :
    symDefect (integralSolution hR A0 A1 f z) = 0 := by
  have hO {A p} (hA : CoeffParity A) (hp : symDefect p = 0) :=
    symDefect_pathInverse hR (g := coeffAct A p) fun r ↦ (congrArg (A $ negSym r) $ sub_eq_zero.1 $ DFunLike.congr_fun hp r).trans $ hA r $ p r
  have hS z : symDefect (seriesP hR A0 A1 f z) = 0 := tsum_mem symDefect.isClosed_ker fun k ↦ by
    induction k using twoStepInduction generalizing z
    all_goals simp_all (maxDischargeDepth := 3) [symDefect_pathInverse, symDefect_deriv]
  simp_all [integralSolution, symDefect_deriv]

open Finset Summable DifferentiableOn in
theorem integralSolution_spec_open (hU : IsOpen U)
    (hA0 : DifferentiableOn ℂ A0 U) (hA1 : DifferentiableOn ℂ A1 U)
    (hf : DifferentiableOn ℂ f U) (hnil : ∀ z r v, (∀ i, i.val < 4 → A1 z r v i = 0) ∧
    ((∀ j, j.val < 4 → v j = 0) → A1 z r v = 0)) :
    DifferentiableOn ℂ (integralSolution hR A0 A1 f) U ∧
    ∀ z ∈ U, integralSolution hR A0 A1 f z = pathInverse hR
      (f z + (coeffAct (A0 z) (integralSolution hR A0 A1 f z) +
        coeffAct (A1 z) (deriv (integralSolution hR A0 A1 f) z))) := by
  let F0 := (pathInverse hR $ f ·)
  have hF0 : DifferentiableOn ℂ F0 U := by fun_prop
  let P := iterP hR A0 A1 F0
  have hI k : DifferentiableOn ℂ (P k) U := twoStepInduction hF0 (step0_holomorphic hR hA0 hF0)
    (fun k ih0 ih1 ↦ (step0_holomorphic hR hA0 ih1).add $ step0_holomorphic hR hA0 $ step0_holomorphic hR hA1 $ ih0.deriv hU) k
  let S := seriesP hR A0 A1 f
  have hS_loc z (hz : z ∈ U) : DifferentiableAt ℂ S z ∧ HasSum (P · z) (S z) ∧
      HasSum (fun k ↦ deriv (P k) z) (deriv S z) := by
    choose σ hs' hDisk using nhds_basis_closedBall.mem_iff.1 $ hU.mem_nhds hz
    choose M hK using (isCompact_closedBall z σ).exists_bound_of_continuousOn (f := fun w ↦ (A0 w, A1 w, F0 w))
      $ (hA0.continuousOn.prodMk $ hA1.continuousOn.prodMk hF0.continuousOn).mono hDisk
    have := (norm_nonneg _).trans $ hK z $ mem_closedBall_self hs'.le
    simp at hK
    have hpb D (hD : 1 ≤ D) {k w} (hw : dist w z + ((k / 2 : ℕ) + 1) * D⁻¹ ≤ σ) :
        PathBound (P k w) (M * (2 * M) ^ k * D ^ (k / 2)) k := by
      have hd : 0 < D⁻¹ := by positivity
      induction k using twoStepInduction generalizing w
      all_goals
        intro r
        choose h0 h1 h2 using hK w $ by nlinarith
        have h3 : PathBound (F0 w) M 0 := fun r ↦ by simpa using (norm_coe_le_norm _ r).trans h2
      simpa [P] using h3 r
      apply (coeffAct_pathBound h0 h3 r).trans
      simp
      bound
      rename_i k ih0 ih1
      push_cast [add_div_right] at hw ⊢
      apply (norm_add_le_of_le (coeffAct_pathBound h0
          (ih1 $ hw.trans' $ by
            gcongr
            norm_cast
            omega) r) ((coeffAct_pathBound h0 $ coeffAct_pathBound h1 fun r ↦ by
            have hs : closedBall w D⁻¹ ⊆ U := (closedBall_subset_closedBall' $ by nlinarith).trans hDisk
            have hc := (hI k).diffContOnCl_ball hs
            refine (congrArg Norm.norm ((evalCLM ℂ r).hasFDerivAt.comp_hasDerivAt w (hc.differentiableAt isOpen_ball $ mem_ball_self hd).hasDerivAt).deriv).symm.trans_le $ (norm_deriv_le_of_forall_mem_sphere_norm_le hd ((evalCLM ℂ r).differentiable.comp_diffContOnCl hc) fun v hv ↦ ih0 (by linarith [mem_sphere.1 hv, dist_triangle v w z]) r).trans_eq ?_
            rw [mul_div_right_comm, div_inv_eq_mul]) r)).trans
      rw [← add_mul]
      gcongr
      grw [pow_le_pow_right₀ hD (n := k / 2 + 1) $ by omega]
      ring_nf
      bound
    let A := 1 ⊔ 2 * M * R
    let E := max 1 (σ / 2)⁻¹
    let u k := M * A * (A ^ 2 * E) ^ (k / 2) / (k / 2)!
    have hsum : Summable u := by
      apply even_add_odd
      all_goals grind [(summable_pow_div_factorial $ A ^ 2 * E).mul_left $ M * A]
    have hbd k w (hw : dist w z < σ / 2) : ‖P k w‖ ≤ u k := by
      set m := k / 2
      refine (norm_le _ $ by positivity).mpr fun r ↦ (hpb (E * (m + 1)) ?_ ?_ r).trans ?_
      bound
      rw [mul_inv_rev, mul_inv_cancel_left₀ $ by positivity]
      linarith [inv_le_of_inv_le₀ (half_pos hs') $ le_max_right 1 _]
      calc _ ≤ M * ((2 * M * R) ^ k * E ^ m) * ((m + 1) ^ m / k !) := by
            grw [abs_le.mpr r.2, mul_pow E]
            ring_nf
            rfl
        _ ≤ M * (A ^ (2 * m + 1) * E ^ m) * (m ! : ℝ)⁻¹ := by
          gcongr
          grw [le_max_right 1 $ 2 * M * R]
          apply pow_le_pow_right₀ (le_max_left _ _)
          omega
          field_simp
          exact_mod_cast (mul_comm _ _).trans_le $ factorial_mul_pow_le_factorial.trans $ factorial_le $ by omega
        _ = u k := by ring
    have hhol := (hI · |>.mono $ (ball_subset_closedBall.trans $ closedBall_subset_closedBall $ half_le_self hs'.le).trans hDisk)
    have hz' : z ∈ _ := mem_ball_self $ half_pos hs'
    use differentiableAt_open (differentiableOn_tsum_of_summable_norm hsum hhol isOpen_ball hbd) isOpen_ball hz',
      hasSum $ of_norm_bounded hsum (hbd · z hz'),
      hasSum_deriv_of_summable_norm hsum hhol isOpen_ball hbd hz'
  have hS_holo : DifferentiableOn ℂ S U := (hS_loc · · |>.1.differentiableWithinAt)
  have h1 : DifferentiableOn ℂ (step1 hR A1 S) U := step0_holomorphic hR hA1 $ hS_holo.deriv hU
  use hS_holo.add h1
  intro z hz
  choose hSz hs hdsum using hS_loc z hz
  let L0z := pathInverse hR ∘L coeffAct (A0 z)
  have hS_eq := ((hasSum_nat_add_iff' 2).mpr hs).unique $ (((hasSum_nat_add_iff' 1).mpr hs).mapL L0z).add
    $ hdsum.mapL $ L0z ∘L pathInverse hR ∘L coeffAct (A1 z)
  unfold integralSolution
  rw [deriv_fun_add hSz $ differentiableAt_open h1 hU hz]
  have hN w : coeffAct (A1 z) (step1 hR A1 S w) = 0 := by
    ext
    simp +contextual [pathInverse, pathInverseVal, coeffAct, coeffActLinear, hnil]
  simp [sum_range_succ, P, symDefect_deriv hN] at hS_eq ⊢
  grind

structure IsSymmetricIntegralSolution R U A0q A1q (f W : Field) : Prop where
  jointly_continuous : ContinuousOn (fun p ↦ W p.1 p.2) $ Icc (-R) R ×ˢ U
  parameter_holomorphic : ∀ r ∈ Icc (-R) R, ∀ i, DifferentiableOn ℂ (W r · i) U
  integral_equation : ∀ r ∈ Icc (-R) R, ∀ z ∈ U, W r z = radialInverse (equationRHS A0q A1q f W) r z
  axis_zero : ∀ z ∈ U, W 0 z = 0

def traceField (G : ℂ → Path R) : Field :=
  fun r z ↦ G z $ projIcc (-R) R (neg_le_self hR) r

end VolterraCore
-- === NavierStokes.VolterraRegularity ===
namespace VolterraRegularity
open VolterraCore
variable [CompleteSpace E] {r : ℝ} {f : ℝ → E}
structure SmoothCoefficientData R U (A0q A1q : Coeff) (f : Field) : Prop where
  forcing : ∀ i, SmOn (fun p ↦ f p.1 p.2 i) $ radialDomain R ×ˢ U
  zeroth : ∀ i k, SmOn (fun p ↦ A0q p.1 p.2 i k) $ radialDomain R ×ˢ U
  first : ∀ i k, SmOn (fun p ↦ A1q p.1 p.2 i k) $ radialDomain R ×ˢ U

end VolterraRegularity
end
-- === NavierStokes.SlowDivergence ===
open ProfileHistories CoordinateAlgebra in
def SlowDivergence.radialFlux h lam (U : Field) (p : Point) :=
  p.1 / L h p.2 *
    (2 * p.2 * U p - 2 * p.2 * (D h + lam) * average U p -
      d p.2 * SimilarityProfile.partialEta (average U) p)
theorem LeadingStress.partialX_hasDerivAt {f w} (hf : DfAt f w) :
    HasDerivAt (fun x ↦ f (x, w.2)) (SimilarityProfile.partialX f w) w.1 := hf.hasFDerivAt.comp_hasDerivAt _
    $ (hasDerivAt_id _).prodMk $ hasDerivAt_const _ _
-- === NavierStokes.PositiveAxisSystem ===
namespace PositiveAxisSystem
variable (K : Type*)
structure Jet where
  (value radial radial2 parameter : K)
structure BaseJet where
  (phi axial : Jet K)
  beta : K
structure SourceJet where
  (angular axial pressureProduct omegaQuotient : K)
open Jet BaseJet SourceJet Finset
variable {K} [Field K] [CharZero K] (h lam C r eta : K) (b : BaseJet K) (s : SourceJet K)
def a := 1 / 2 + h
def dScale := 1 / 2 - h
def edge := 1 - eta ^ 2
def ell := 1 - 2 * h * eta ^ 2
def angularPower := -a h - 1 / 2
def axialPower := -a h
def inverseSquare := (C ^ 2)⁻¹
section
variable (power eta X : K)
def timeValue j :=
  (-power * value j + dScale h * eta * parameter j + X * radial j) / ell h eta
def axialValue j :=
  (2 * eta * power * value j + edge eta * parameter j - 2 * eta * X * radial j) / ell h eta
end
def betaValue u k :=
  (2 * eta * (a h - lam) * value u - 2 * eta * (dScale h + lam) * value k -
    edge eta * (parameter u + parameter k)) / ell h eta
def pressureSource :=
  inverseSquare C * pressureProduct s - omegaQuotient s / 2
def ExpandedEquations lam X phi u k p :=
  let E P J B c := timeValue h (P + lam) eta X J + value b.axial * axialValue h (P + lam) eta X J +
    value u * axialValue h P eta X B + beta b * (X * radial J + c * value J) + betaValue h lam eta u k * (X * radial B + c * value B)
  X * (radial u + radial k) + value k = 0 ∧
  radial p = 2 * inverseSquare C * value b.phi * value phi + pressureSource C s ∧
  2 * (X * radial2 phi + 2 * radial phi) = E (angularPower h) phi b.phi 1 + angular s ∧
  2 * (X * radial2 u + radial u) = E (axialPower h) u b.axial 0 + axialValue h (-2 * a h + lam) eta X p + axial s
def A0 :=
  let M := 1 - 2 * eta * value b.axial
  let R := M / ell h eta + beta b
  let Gphi := r ^ 2 * radial b.phi + value b.phi
  let Gu := r ^ 2 * radial b.axial
  !![0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 0, -1;
     4 * r * inverseSquare C * value b.phi, 0, 0, 0, 0, 0;
     2 * (beta b - (angularPower h + lam) * M / ell h eta),
       2 * (axialValue h (angularPower h) eta (r ^ 2) b.phi +
         2 * eta * (a h - lam) * Gphi / ell h eta),
       -4 * eta * (dScale h + lam) * Gphi / ell h eta, 0, r * R, 0;
     -8 * eta * r ^ 2 * inverseSquare C * value b.phi / ell h eta,
       2 * (-(axialPower h + lam) * M / ell h eta +
         axialValue h (axialPower h) eta (r ^ 2) b.axial +
         2 * eta * (a h - lam) * Gu / ell h eta),
       -4 * eta * (dScale h + lam) * Gu / ell h eta,
       4 * eta * (-2 * a h + lam) / ell h eta, 0, r * R]
def A1 :=
  let H := dScale h * eta + edge eta * value b.axial
  let Gphi := r ^ 2 * radial b.phi + value b.phi
  let Gu := r ^ 2 * radial b.axial
  !![0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0;
     2 * H / ell h eta, -2 * edge eta * Gphi / ell h eta,
       -2 * edge eta * Gphi / ell h eta, 0, 0, 0;
     0, 2 * (H - edge eta * Gu) / ell h eta,
       -2 * edge eta * Gu / ell h eta, 2 * edge eta / ell h eta, 0, 0]
def forcing : Fin 6 → K :=
  ![0, 0, 0, 2 * r * pressureSource C s, 2 * angular s,
    2 * axial s - 4 * eta * r ^ 2 * pressureSource C s / ell h eta]
def slowPower (n : ℕ) := 2 * (n : K) * h
section
variable (n : ℕ) (F : ℕ → ℕ → K)
def convolution :=
  ∑ i ∈ range (n + 1), F i (n - i)
def lowerConvolution :=
  ∑ i ∈ range (n - 1), F (i + 1) (n - (i + 1))
end
theorem convolution_split (hn : 0 < n) (F : ℕ → ℕ → K) :
    convolution n F = F 0 n + F n 0 + lowerConvolution n F := by
  cases n
  omega
  unfold convolution lowerConvolution
  grind [sum_range_succ', sum_range_succ]
variable (X : K) (n : ℕ) (phi u : ℕ → Jet K) (beta : ℕ → K)
def angularConvection i j :=
  beta i * (X * radial (phi j) + value (phi j)) +
    value (u i) * axialValue h (angularPower h + slowPower h j) eta X (phi j)
def axialConvection i j :=
  beta i * X * radial (u j) +
    value (u i) * axialValue h (axialPower h + slowPower h j) eta X (u j)
def PositiveOrderEquations k p
    previousAngularDiffusion previousAxialDiffusion omegaQuotient :=
  X * (radial (u n) + radial k) + value k = 0 ∧
  radial p = inverseSquare C * convolution n (fun i j ↦ value (phi i) * value (phi j)) -
    omegaQuotient / 2 ∧
  2 * (X * radial2 (phi n) + 2 * radial (phi n)) =
    timeValue h (angularPower h + slowPower h n) eta X (phi n) +
      convolution n (angularConvection h eta X phi u beta) - previousAngularDiffusion ∧
  2 * (X * radial2 (u n) + radial (u n)) =
    timeValue h (axialPower h + slowPower h n) eta X (u n) +
      convolution n (axialConvection h eta X u beta) +
      axialValue h (-2 * a h + slowPower h n) eta X p - previousAxialDiffusion
open SimilarityProfile VolterraCore LeadingStress
def actualJet (f : InnerProfile) (w : InnerPoint) : Jet ℝ :=
  ⟨f w, partialX f w, partialX (partialX f) w, partialEta f w⟩
variable {f : InnerProfile} {eta r X : ℝ}
theorem partialX_contDiffAt
    (hf : ContDiffAt ℝ 2 f w) : ContDiffAt ℝ 1 (partialX f) w := (hf.fderiv_right le_rfl).clm_apply contDiffAt_const
theorem hasDerivAt_squareProfile
    (hf : DfAt f (r ^ 2, eta)) :
    HasDerivAt (fun s ↦ f (s ^ 2, eta)) (2 * r * partialX f (r ^ 2, eta)) r :=
  ((partialX_hasDerivAt hf).comp_of_eq r (hasDerivAt_pow 2 r) rfl).congr_deriv $ by grind
theorem hasDerivAt_parameterProfile
    (hf : DfAt f (X, eta)) :
    HasDerivAt (fun z ↦ f (X, z)) (partialEta f (X, eta)) eta := hf.hasFDerivAt.comp_hasDerivAt eta $ (hasDerivAt_const eta X).prodMk $ hasDerivAt_id eta
variable (h power : ℝ)
def precedingDiffusion (F : ℕ → InnerProfile) (n : ℕ) : InnerProfile :=
  if n = 0 then fun _ ↦ 0 else
    Z h (power + slowPower h (n - 1) - dScale h)
      $ Z h (power + slowPower h (n - 1)) $ F $ n - 1
abbrev CoefficientData := Fin 11 → ℝ × ℂ → ℂ
variable (h lam C : ℂ) (F : CoefficientData) (X : ℝ) (z : ℂ)
def coefficientBase : BaseJet ℂ :=
  ⟨⟨F 0 (X, z), F 1 (X, z), 0, F 2 (X, z)⟩, ⟨F 3 (X, z), F 4 (X, z), 0, F 5 (X, z)⟩, F 6 (X, z)⟩
def coefficientSource : SourceJet ℂ :=
  ⟨F 7 (X, z), F 8 (X, z), F 9 (X, z), F 10 (X, z)⟩
def coefficient0 : Coeff :=
  fun r z ↦ A0 h lam C r z $ coefficientBase F (r ^ 2) z
def coefficient1 : Coeff :=
  fun r z ↦ A1 h r z $ coefficientBase F (r ^ 2) z
def sourceField : Field :=
  fun r z ↦ forcing h C r z $ coefficientSource F (r ^ 2) z
end PositiveAxisSystem
-- === NavierStokes.PositiveAxisExistence ===
namespace PositiveAxisExistence
open VolterraCore VolterraRegularity HolomorphicFamily EvenRadialDescent PositiveAxisSystem Matrix BoundaryAxisJets Fin SimilarityProfile
def matrixOperator : (Fin 6 → Fin 6 → ℂ) →L[ℂ] Vec →L[ℂ] Vec :=
  LinearMap.toContinuousLinearMap
    { toFun A := LinearMap.toContinuousLinearMap $ toLin' $ of A
      map_add' A B := by simp [← of_add_of]
      map_smul' c A := by simp [← smul_of] }
@[simp] theorem matrixOperator_apply (A : Matrix (Fin 6) (Fin 6) ℂ) v :
    matrixOperator (fun i j ↦ A i j) v = A.mulVec v := rfl

def matrixPath R (A : Coeff) : ℂ → CoeffPath R :=
  family (Icc (-R) R) fun p ↦ matrixOperator fun i j ↦ A p.2 p.1 i j
def forcingPath R (f : Field) : ℂ → Path R :=
  family (Icc (-R) R) fun p ↦ f p.2 p.1
theorem matrixPath_parity (hpar : ∀ r z i j, A (-r) z i j * paritySign j = -paritySign i * A r z i j) z :
    CoeffParity $ matrixPath R A z := by
  intro s v
  unfold matrixPath family
  split_ifs
  funext i
  simp [mulVec, dotProduct, ← mul_assoc, hpar, Finset.mul_sum]
  simp

section
variable {R T : ℝ} (hRT : R < T := by assumption) {U}
include hRT
theorem symmetricInterval_subset_radialDomain :
    Icc (-R) R ⊆ radialDomain T := fun _ ↦ by
  simp [abs_lt]
  grind
section
variable {A : Coeff} (hA : ∀ i j, SmOn (fun p ↦ A p.1 p.2 i j) $ radialDomain T ×ˢ U)
include hA
theorem matrixPath_holomorphic (hU : IsOpen U)
    (hhol : ∀ r ∈ radialDomain T, ∀ i j, DifferentiableOn ℂ (A r · i j) U) :
    DifferentiableOn ℂ (matrixPath R A) U :=
  holoFamily hU isOpen_ball
    symmetricInterval_subset_radialDomain
    ((matrixOperator.restrictScalars ℝ).contDiff.comp_contDiffOn $
      (contDiffOn_pi.mpr (contDiffOn_pi.mpr $ hA ·)).comp (contDiffOn_snd.prodMk contDiffOn_fst) $
        mapsTo_swap_prod _ _)
    fun r hr ↦ by
      have := hhol r $ symmetricInterval_subset_radialDomain hRT hr
      dsimp
      fun_prop

theorem matrixPath_apply (hz : z ∈ U) r : matrixPath R A z r = matrixOperator fun i j ↦ A r z i j :=
  family_apply_of_joint symmetricInterval_subset_radialDomain (matrixOperator.continuous.comp_continuousOn $ (contDiffOn_pi.mpr (contDiffOn_pi.mpr $ hA ·)).continuousOn.comp continuous_swap.continuousOn $ mapsTo_swap_prod _ _) hz r

end
variable {f : Field} (hf : ∀ i, SmOn (fun p ↦ f p.1 p.2 i) $ radialDomain T ×ˢ U)
include hf
theorem forcingPath_holomorphic (hU : IsOpen U)
    (hhol : ∀ r ∈ radialDomain T, ∀ i, DifferentiableOn ℂ (f r · i) U) :
    DifferentiableOn ℂ (forcingPath R f) U :=
  holoFamily hU isOpen_ball
    symmetricInterval_subset_radialDomain
    ((contDiffOn_pi.mpr hf).comp (contDiffOn_snd.prodMk contDiffOn_fst) $ mapsTo_swap_prod _ _)
    fun r hr ↦ differentiableOn_pi.mpr $ hhol r $ symmetricInterval_subset_radialDomain hRT hr

theorem forcingPath_apply (hz : z ∈ U) r : forcingPath R f z r = f r z :=
  family_apply_of_joint symmetricInterval_subset_radialDomain ((contDiffOn_pi.mpr hf).continuousOn.comp continuous_swap.continuousOn $ mapsTo_swap_prod _ _) hz r
end

structure LowerInputRegularity T U h (F : CoefficientData) : Prop where
  radial_smooth : ∀ i, SmOn (fun p ↦ F i (p.1 ^ 2, p.2)) $ radialDomain T ×ˢ U
  holomorphic : ∀ r ∈ radialDomain T, ∀ i, DifferentiableOn ℂ (fun z ↦ F i (r ^ 2, z)) U
  denominator : ∀ z ∈ U, ell h z ≠ 0
def positiveSolution {R : ℝ} (hR : 0 ≤ R) (h lam C : ℂ) (F : CoefficientData) : Field :=
  traceField hR $ integralSolution hR (matrixPath R $ coefficient0 h lam C F)
    (matrixPath R $ coefficient1 h F) $ forcingPath R $ sourceField h C F
section
variable {R T} (hR : 0 ≤ R) (hRT : R < T) {U} (hU : IsOpen U)
  {h} (lam C : ℂ) {F} (hF : LowerInputRegularity T U h F)
include hF in
theorem LowerInputRegularity.smooth (hRT : R ≤ T) :
    SmoothCoefficientData R U (coefficient0 h lam C F) (coefficient1 h F) $ sourceField h C F := by
  choose G hG using (⟨_, fun _ _ ↦ rfl⟩ : ∃ G : _ → ℝ × ℂ → ℂ, ∀ i p, F i (p.1 ^ 2, p.2) = G i p)
  have := (hF.radial_smooth · |>.mono $ prod_mono_left $ ball_subset_ball hRT)
  unfold coefficient0 coefficient1 sourceField A0 A1 forcing coefficientBase coefficientSource pressureSource axialValue ell edge
  constructor
  all_goals
    intro i
    fin_cases i
  all_goals try
    intro j
    fin_cases j
  all_goals
    simp only [SmOn, of_apply, div_eq_mul_inv, reduceFinMk, cons_val, hG, ← ofRealCLM_apply] at this ⊢
    fun_prop (disch := exact fun w hw ↦ hF.denominator _ hw.2)
theorem positiveSolution_parity (hr : r ∈ Icc (-R) R) :
    positiveSolution hR h lam C F (-r) z = parityVec (positiveSolution hR h lam C F r z) := by
  unfold positiveSolution traceField coefficient0 coefficient1 sourceField A0 A1 forcing
  rw [projIcc_of_mem _ hr, projIcc_of_mem (x := -r) _ (negSym ⟨r, hr⟩).2]
  refine DFunLike.congr_fun (sub_eq_zero.1 $ integralSolution_parity hR (matrixPath_parity ?_) (matrixPath_parity ?_) ?_ z) ⟨r, hr⟩
  pick_goal 3
  intro w s
  unfold forcingPath family
  split_ifs
  all_goals simp [paritySign, forall_fin_succ, funext_iff]
include hRT hU hF

theorem positiveSolution_spec :
    IsSymmetricIntegralSolution R U (coefficient0 h lam C F) (coefficient1 h F)
      (sourceField h C F) $ positiveSolution hR h lam C F := by
  have hs := hF.smooth lam C le_rfl
  have hsol := integralSolution_spec_open hR hU (matrixPath_holomorphic hRT hs.zeroth hU fun r hr i j ↦ ?_) (matrixPath_holomorphic hRT hs.first hU fun r hr i j ↦ ?_) (forcingPath_holomorphic hRT hs.forcing hU fun r hr i ↦ ?_) (fun z r v ↦ by
    unfold matrixPath family; split_ifs
    simp only [coe_mk, matrixOperator_apply]; simp +contextual [forall_fin_succ, funext_iff, mulVec, dotProduct, sum_univ_succ, coefficient1, A1]
    simp)
  obtain ⟨hWholo, hWeq⟩ := hsol
  unfold positiveSolution
  set W := integralSolution hR _ _ _
  refine ⟨continuous_eval.comp_continuousOn $
      (hWholo.continuousOn.comp continuousOn_snd fun _ ↦ And.right).prodMk
      ((continuous_projIcc (h := by linarith)).comp continuous_fst).continuousOn,
    fun r _ i ↦ differentiableOn_pi.1 ((evalCLM ℂ _).differentiable.comp_differentiableOn hWholo) i, fun r hr z hz ↦ funext fun i ↦ ?_,
    fun z hz ↦ funext fun i ↦ ?_⟩
  · simp only [traceField]
    rw [projIcc_of_mem _ hr, hWeq z hz]
    refine congrArg (r • · : ℂ → ℂ) $ integral_congr fun t ht ↦ congrArg (t ^ exponent i • ·) ?_
    rw [uIcc_of_le zero_le_one] at ht
    let s := scaleSym t ⟨r, hr⟩
    have hs_val : (s : ℝ) = t * r := scaleSym_val ht
    have hs_proj : projIcc (-R) R (by linarith) (t * r) = s := by rw [← hs_val, projIcc_val]
    have hder : deriv W z s = parameterDeriv (traceField hR W) (t * r) z := funext fun j ↦ by
      change ((ContinuousLinearMap.proj j).comp $ evalCLM ℂ s) (deriv W z) = deriv (W · (projIcc (-R) R _ $ t * r) j) z
      rw [hs_proj, ← (((ContinuousLinearMap.proj j).comp $ evalCLM ℂ s).hasFDerivAt.comp_hasDerivAt z (hWholo.differentiableAt_open hU hz).hasDerivAt).deriv]; rfl
    change (forcingPath R _ z s + (matrixPath R _ z s (W z s) + matrixPath R _ z s (deriv W z s))) i = _
    rw [forcingPath_apply hRT hs.forcing hz, matrixPath_apply hRT hs.zeroth hz, matrixPath_apply hRT hs.first hz, hder]
    simp [equationRHS, matrixAction, traceField, hs_proj, hs_val]
  · simp only [traceField]
    rw [projIcc_of_mem _ ⟨by linarith, hR⟩, hWeq z hz]
    exact zero_smul ℝ _
  all_goals obtain ⟨G, hG⟩ : ∃ G : _ → ℂ → ℂ, ∀ i z, F i (r ^ 2, z) = G i z := ⟨_, fun _ _ ↦ rfl⟩
  all_goals have := hF.holomorphic r hr
  all_goals fin_cases i
  all_goals try fin_cases j
  all_goals simp only [coefficient0, coefficient1, sourceField, A0, A1, forcing, of_apply,
      coefficientBase, coefficientSource, pressureSource, axialValue, ell, edge,
      reduceFinMk, cons_val, hG] at this ⊢
  all_goals fun_prop (disch := exact hF.denominator)

theorem positiveSolution_jointly_smooth :
    ∀ i, SmOn (fun p ↦ positiveSolution hR h lam C F p.1 p.2 i) $ radialDomain R ×ˢ U := by
  rcases positiveSolution_spec hR hRT hU lam C hF with ⟨hWj, hWh, hWi⟩
  rcases hF.smooth lam C hRT.le with ⟨hfo, hz0, hz1⟩
  intro i p hp
  choose δ hdq hball using isOpen_iff.1 hU _ hp.2
  choose ρ hmono hrx h' using exists_seq_strictMono_tendsto' hdq
  have hDisk j := (closedBall_subset_ball (hrx j).2).trans hball
  have hWc := continuousOn_pi.1 $ hWj.mono $ prod_mono_left radialDomain_subset_Icc
  have hboot (n : ℕ) j i : ContDiffOn ℝ n (family (closedBall p.2 $ ρ j) fun q ↦ positiveSolution hR h lam C F q.1 q.2 i) $ radialDomain R := by
    induction n generalizing j i
    exact contDiffOn_zero.2 $ continuousOn_family $ (hWc i).mono $ prod_mono_right $ hDisk j
    rename_i n ih
    have hfam {G : _ → ℂ} (hG : SmOn G $ radialDomain R ×ˢ U) := contDiffOn_infty.1 (contDiffOn_family_of_joint isOpen_ball hU (hDisk j) hG) n
    have hg := (hfam $ hfo i).add $ .sum (s := .univ) fun k _ ↦ ((hfam $ hz0 i k).mul $ ih j k).add
      $ (hfam $ hz1 i k).mul $ ((derivativeCLM _ $ hmono $ lt_add_one j).contDiff.restrict_scalars ℝ).comp_contDiffOn $ ih _ k
    apply (regularPrimitive_contDiffOn_succ (exponent i) hg).congr
    intro r hr
    ext z
    rw [family_apply_of_joint (hDisk j) (hWc i) hr, hWi r (radialDomain_subset_Icc hr) z $ hDisk j z.2]
    refine congrArg (r • ·) $ (integral_congr ?_).trans $ (evalCLM ℝ z).intervalIntegral_comp_comm $ ((continuousOn_pow _).smul $ hg.continuousOn.comp ?_ fun _ ↦ scaled_mem_radialDomain hr).intervalIntegrable
    intro t ht
    have hs := scaled_mem_radialDomain hr ht
    unfold equationRHS matrixAction parameterDeriv mulVec dotProduct
    simp [family_apply_of_joint (hDisk j) _ hs, ContDiffOn.continuousOn (n := ∞) (𝕜 := ℝ), hfo, hz0, hz1, hWc,
      fun k ↦ derivativeCLM_apply_of_eq _ (hmono $ lt_add_one j) _ _ ((hWh _ (radialDomain_subset_Icc hs) k).diffContOnCl_ball $ hDisk _) $ family_apply_of_joint (hDisk _) (hWc k) hs,
      Finset.sum_add_distrib]
    fun_prop
  exact ((contDiffOn_of_disk_family _ (hrx 0).1 (contDiffOn_infty.2 (hboot · 0 i))
    (fun r hr ↦ (hWh r (radialDomain_subset_Icc hr) i).mono $ ball_subset_closedBall.trans $ hDisk 0)
    fun _ ↦ family_apply_of_joint (hDisk 0) $ hWc i).contDiffAt $ (isOpen_ball.prod isOpen_ball).mem_nhds ⟨hp.1, mem_ball_self (hrx 0).1⟩).contDiffWithinAt

end

variable (W : Field) (i) (p : R2) (h n)
def realRadialComponent :=
  re (W p.1 p.2 i)
def xProfile :=
  descend (realRadialComponent W i) p
def newBeta (u k : InnerProfile) : InnerProfile :=
  fun w ↦ betaValue h (slowPower h n) w.2 (actualJet u w) $ actualJet k w
end PositiveAxisExistence
-- === NavierStokes.SlowRecursion ===
theorem EvenRadialDescent.bump_retract {c : ℝ} (b : ContDiffBump c) x :
    c + b x * (x - c) ∈ ball c b.rOut := by
  by_cases h : dist x c < b.rOut
  simp_all [Real.dist_eq, abs_of_nonneg b.nonneg]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) b.le_one) h
  simp_all [b.zero_of_le_dist, b.rOut_pos]
namespace SlowRecursion
open AxisSourceRegularity BoundaryAxisJets EvenRadialDescent PositiveAxisExistence PositiveAxisSystem ProfileHistories SimilarityProfile VolterraRegularity ComplexConjugate LeadingStress
open Finset (range sum_range)
open WellFounded (fix_eq)
variable {X eta r core buffer : ℝ} {z : ℂ}
abbrev Raw := ℝ × ℂ → ℂ
structure Regular R U (F : Raw) : Prop where
  smooth : SmOn F $ Ioo (-R) R ×ˢ U
  holomorphic : ∀ r ∈ Ioo (-R) R, DifferentiableOn ℂ (fun z ↦ F (r, z)) U
  even : ∀ z ∈ U, ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)
  real : ∀ r ∈ Ioo (-R) R, ∀ eta : ℝ, ↑eta ∈ U → im (F (r, eta)) = 0
open Regular
section
variable {R U F G} (hF : Regular R U F) (hG : Regular R U G)
include hF hG
theorem Regular.add : Regular R U $ F + G :=
  ⟨hF.smooth.add hG.smooth, fun r hr ↦ (holomorphic hF r hr).add $ holomorphic hG r hr, by simp +contextual [even hF, even hG], by simp +contextual [real hF, real hG]⟩
theorem Regular.mul : Regular R U $ F * G :=
  ⟨hF.smooth.mul hG.smooth, fun r hr ↦ (holomorphic hF r hr).mul $ holomorphic hG r hr, by simp +contextual [even hF, even hG], by simp +contextual [real hF, real hG]⟩
end
section
variable (R U)
theorem Regular.const (c : ℝ) :
    Regular R U fun _ ↦ c := by
  constructor
  all_goals simp [contDiffOn_const]
def regularAlgebra : Subalgebra ℝ Raw where
  carrier := {F | Regular R U F}
  add_mem' := add
  mul_mem' := mul
  algebraMap_mem' := const R U
abbrev AxisFunction := ↥(regularAlgebra R U)
def realConstant c :=
  algebraMap ℝ (AxisFunction R U) c
def squaredRadius : AxisFunction R U :=
  ⟨fun p ↦ ↑(p.1 ^ 2),
    ofRealCLM.contDiff.comp_contDiffOn $ contDiffOn_fst.pow 2,
    by simp,
    by simp, by simp [-ofReal_pow]⟩
def parameter : AxisFunction R U :=
  ⟨Prod.snd,
    contDiffOn_snd,
    fun _ _ ↦ differentiableOn_id, by simp, by simp⟩
instance {R U} : CoeFun (AxisFunction R U) fun _ ↦ Raw := ⟨fun F ↦ F.1⟩
def denominatorFunction h :=
  1 - realConstant R U (2 * h) * parameter R U ^ 2
theorem denominatorFunction_apply h p :
    denominatorFunction R U h p = ell ↑h p.2 := by
  unfold denominatorFunction parameter realConstant ell
  simp
variable {R U} (F : AxisFunction R U)
theorem AxisFunction.smooth :
    SmOn F $ Ioo (-R) R ×ˢ U := F.2.smooth
theorem AxisFunction.even
    {r} (hr : r ∈ Ioo (-R) R) {z} (hz : z ∈ U) : F (-r, z) = F (r, z) :=
  F.2.even z hz r hr
def inverse
    (hF : ∀ p ∈ Ioo (-R) R ×ˢ U, F p ≠ 0) : AxisFunction R U :=
  ⟨fun p ↦ (F p)⁻¹,
    F.smooth.inv hF,
    fun r hr ↦ (holomorphic F.2 r hr).inv fun z hz ↦ hF _ ⟨hr, hz⟩,
    by simp +contextual [F.even], by simp +contextual [real F.2]⟩
def profile
    (p : R2) := re (F (sqrt p.1, p.2))
def complexProfile
    (p : ℝ × ℂ) := F (sqrt p.1, p.2)
theorem complexProfile_square (hr : r ∈ Ioo (-R) R) (hz : z ∈ U) :
    complexProfile F (r ^ 2, z) = F (r, z) := by
  cases abs_choice r
  all_goals simp [complexProfile, sqrt_sq_eq_abs, *, F.even hr hz]
end
theorem im_deriv_zero (hS : IsOpen S) {f : ℝ → ℂ}
    (hreal : ∀ x ∈ S, im (f x) = 0) (hx : x ∈ S) : im (deriv f x) = 0 :=
  conj_eq_iff_im.1 $ deriv.star.symm.trans $ deriv_eq $ eventually_of_mem (hS.mem_nhds hx) fun y ↦ conj_eq_iff_im.2 ∘ hreal y
structure Domain (R : ℝ) (U : Set ℂ) (h : ℝ) : Prop where
  positive : 0 < R
  open_set : IsOpen U
  conjugate : ∀ z ∈ U, conj z ∈ U
  denominator : ∀ z ∈ U, ell ↑h z ≠ 0
theorem Domain.restrict {S h} (c : Domain R U h)
    (hS : 0 < S) : Domain S U h := { c with positive := hS }
local instance instGSPOpen : CoeOut (Domain R U h) (IsOpen U) := ⟨Domain.open_set⟩
section
variable {R S U}
def restrict (hSR : S ≤ R) (F : AxisFunction R U) : AxisFunction S U :=
  ⟨F, have h := Ioo_subset_Ioo (neg_le_neg hSR) hSR
    ⟨F.smooth.mono $ prod_mono_left h, (holomorphic F.2 · $ h ·), (even F.2 · · · $ h ·), (real F.2 · $ h ·)⟩⟩
section
variable (hU : IsOpen U) (F : AxisFunction R U)
include hU
def radialDerivative : AxisFunction R U :=
  ⟨reduceFamily F,
    reduceFamily_contDiffOn isOpen_Ioo hU scaled_mem_open F.smooth,
    fun r hr ↦
      have hD := radialPartial_contDiffOn isOpen_Ioo hU F.smooth
      (intervalIntegral_holomorphic hU (isOpen_Ioo.preimage $ continuous_mul_right r)
        (scaled_mem_open r hr) ((radialPartial_contDiffOn isOpen_Ioo hU hD).comp
        ((contDiffOn_snd.mul contDiffOn_const).prodMk contDiffOn_fst) fun _ ↦ And.symm) fun t ht ↦
        radialPartial_holomorphic isOpen_Ioo hU hD (fun _ ↦ radialPartial_holomorphic isOpen_Ioo hU F.smooth F.2.holomorphic)
          $ scaled_mem_open r hr t ht).const_smul _,
    fun z hz _ hr ↦ reduceFamily_even_on isOpen_Ioo
      scaled_mem_open
      (even F.2 z hz) hr,
    fun r hr eta heta ↦ conj_eq_iff_im.1 $ by
      simp [reduceFamily, ← intervalIntegral_conj, map_ofNat]
      exact integral_congr fun t ht ↦ conj_eq_iff_im.2 $ im_deriv_zero isOpen_Ioo (fun _ ↦ im_deriv_zero isOpen_Ioo (real F.2 · · eta heta)) $ scaled_mem_open r hr t $ by simp_all⟩
def parameterDerivative : AxisFunction R U :=
  ⟨complexPartial F,
    complexPartial_contDiffOn isOpen_Ioo hU F.smooth F.2.holomorphic,
    fun r hr ↦ (holomorphic F.2 r hr).deriv hU,
    fun z hz r hr ↦ deriv_eq $ eventually_of_mem (hU.mem_nhds hz) fun _ ↦ F.even hr,
    fun _ hr _ heta ↦ (((holomorphic F.2 _ hr).differentiableAt_open hU heta).hasDerivAt.comp_ofReal.deriv ▸ im_deriv_zero (hU.preimage continuous_ofReal) (real F.2 _ hr) heta :)⟩
end
def realSymmetrization (F : Raw) p :=
  (F p + conj (F (p.1, conj p.2))) / 2
def symmetrize (hU : IsOpen U)
    (hconj : ∀ z ∈ U, conj z ∈ U) (F : Raw)
    (hs : SmOn F $ Ioo (-R) R ×ˢ U)
    (hh : ∀ r ∈ Ioo (-R) R, DifferentiableOn ℂ (fun z ↦ F (r, z)) U)
    (he : ∀ z ∈ U, ∀ r ∈ Ioo (-R) R, F (-r, z) = F (r, z)) : AxisFunction R U :=
  ⟨realSymmetrization F,
    (hs.add $ conjCLE.contDiff.comp_contDiffOn $ hs.comp (contDiffOn_fst.prodMk $ conjCLE.contDiff.comp_contDiffOn contDiffOn_snd)
      $ (mapsTo_id _).prodMap hconj).div_const _,
    fun r hr ↦ ((hh r hr).add fun z hz ↦ (differentiableAt_conj_conj_iff.2 $ (hh r hr).differentiableAt
        $ hU.mem_nhds $ hconj z hz).differentiableWithinAt).div_const _,
    by simp +contextual [realSymmetrization, he, hconj],
    by simp [realSymmetrization]⟩
section
variable (hR : 0 < R) (hU : IsOpen U) {F : AxisFunction R U} (hX : X ∈ Ioo 0 (R ^ 2)) (heta : ↑eta ∈ U)
attribute [local fun_prop] ContDiffBump.contDiff
include hR hU in
theorem profile_smooth :
    SmOn (profile F) $ Ico 0 (R ^ 2) ×ˢ (ofReal ⁻¹' U) := fun ⟨X,p⟩ ⟨⟨h1, h2⟩, h3⟩ ↦ by
  choose A hA hAU using isOpen_iff.mp (hU.preimage continuous_ofReal) p h3
  have := (sqrt_lt' hR).2 h2
  let b : ContDiffBump p := ⟨_, A, half_pos hA, half_lt_self hA⟩
  let c : ContDiffBump (0 : ℝ) := ⟨(√X + R)/2, R, by positivity, by linarith⟩
  let g (x : R2) := (c x.1 * x.1, ofRealCLM $ p + b x.2 * (x.2-p))
  have hm x : g x ∈ Ioo (-R) R ×ˢ U :=
    ⟨abs_lt.mp $ by simpa [g] using bump_retract c x.1, hAU $ bump_retract b _⟩
  refine ((descend_smoothOn (reCLM.contDiff.comp $ F.smooth.comp_contDiff (by fun_prop) hm) (fun t r ↦ by
    have := hm (r,t)
    simpa [g, c.neg] using congrArg re $ F.even this.1 this.2) _ $ mk_mem_prod h1 trivial).congr_of_eventuallyEq_insert
    $ nhdsWithin_le_nhds ?_).mono $ prod_mono Ico_subset_Ici_self $ subset_univ _
  filter_upwards [continuousAt_snd $ closedBall_mem_nhds p b.rIn_pos,
    continuous_fst.sqrt.continuousAt $ closedBall_mem_nhds_of_mem $ show √X ∈ ball 0 c.rIn by
      simp
      grind [sqrt_nonneg X]] with z hz1 hz2
  unfold descend profile g
  simp [b.one_of_mem_closedBall hz1,
    c.one_of_mem_closedBall hz2]
variable (F)
include hR hX
theorem sqrt_mem :
    sqrt X ∈ Ioo (-R) R := by grind [sqrt_nonneg, sqrt_lt']
include heta
theorem complexProfile_real :
    complexProfile F (X, eta) = profile F (X, eta) :=
  ext rfl $ real F.2 _ (sqrt_mem hR hX) eta heta
include hU
theorem profile_contDiffAt : SmAt (profile F) (X, eta) :=
  (profile_smooth hR hU).contDiffAt $ prod_mem_nhds (Ico_mem_nhds hX.1 hX.2) $ (hU.preimage continuous_ofReal).mem_nhds heta
variable {hU}
theorem radialDerivative_value :
    complexProfile (radialDerivative hU F) (X, eta) =
      partialX (profile F) (X, eta) := by
  have hr := sqrt_mem hR hX
  have hf : SmOn (fun s ↦ F (s, eta)) _ := F.smooth.comp (by fun_prop) fun _ hs ↦ mk_mem_prod hs heta
  have hdF := (hf.contDiffAt_open isOpen_Ioo hr).diffAt.hasDerivAt.scomp X $ hasDerivAt_sqrt hX.1.ne'
  rw [one_div, ← show _ = deriv _ _ from reduceFamily_identity_on isOpen_Ioo ⟨by linarith, hR⟩ ordConnected_Ioo hf (even F.2 _ heta) hr, inv_smul_smul₀ $ mul_ne_zero two_ne_zero $ sqrt_ne_zero'.2 hX.1] at hdF
  exact hdF.unique $ (partialX_hasDerivAt $ (profile_contDiffAt hR hU F hX heta).diffAt).ofReal_comp.congr_of_eventuallyEq $ eventually_of_mem (isOpen_Ioo.mem_nhds hX) fun Y hY ↦ complexProfile_real hR F hY heta
theorem parameterDerivative_value :
    complexProfile (parameterDerivative hU F) (X, eta) =
      partialEta (profile F) (X, eta) :=
  (((holomorphic F.2 _ $ sqrt_mem hR hX).differentiableAt_open hU heta).hasDerivAt.real_of_complex.unique $ hasDerivAt_parameterProfile $ (profile_contDiffAt hR hU F hX heta).diffAt) ▸ complexProfile_real hR _ hX heta
end
@[simp] theorem complexProfile_ops : (∀ p, complexProfile (parameter R U) p = p.2) ∧
    (∀ b p, complexProfile (realConstant R U b) p = b) ∧ (∀ p, complexProfile (1 : AxisFunction R U) p = 1) ∧
    (∀ p, complexProfile (0 : AxisFunction R U) p = 0) ∧ (∀ (F : AxisFunction R U) k p, complexProfile (F ^ k) p = complexProfile F p ^ k) ∧
    (∀ (F : AxisFunction R U) p, complexProfile (-F) p = -complexProfile F p) ∧
    ∀ (F G : AxisFunction R U) p, complexProfile (F * G) p = complexProfile F p * complexProfile G p ∧
      complexProfile (F - G) p = complexProfile F p - complexProfile G p ∧
      complexProfile (F + G) p = complexProfile F p + complexProfile G p :=
  by aesop
@[simp] theorem complexProfile_squaredRadius R U {X} (hX : 0 ≤ X) z :
    complexProfile (squaredRadius R U) (X, z) = X :=
  congrArg ofReal $ sq_sqrt hX
@[simp] theorem complexProfile_sum {ι R U}
    s (F : ι → AxisFunction R U) p :
    complexProfile (∑ i ∈ s, F i) p = ∑ i ∈ s, complexProfile (F i) p := by
  unfold complexProfile
  simp
variable {h} (c : Domain R U h)
def inverseDenominator :=
  inverse (denominatorFunction R U h) fun p hp ↦ denominatorFunction_apply .. ▸ c.denominator _ hp.2
def timeOperator b F :=
  (-realConstant R U b * F + realConstant R U (1 / 2 - h) * parameter R U *
    parameterDerivative c F + squaredRadius R U * radialDerivative c F) *
    inverseDenominator c
def axialOperator b F :=
  (realConstant R U 2 * parameter R U * realConstant R U b * F +
    (1 - parameter R U ^ 2) * parameterDerivative c F -
    realConstant R U 2 * parameter R U * squaredRadius R U *
      radialDerivative c F) * inverseDenominator c
@[simp] theorem complexProfile_inverseDenominator p :
    complexProfile (inverseDenominator c) p = (ell ↑h p.2)⁻¹ :=
  congrArg Inv.inv $ denominatorFunction_apply ..
section
variable (b) (F phi u beta : ℕ → AxisFunction R U) (n)
def priorDiffusion :=
  if n = 0 then 0 else
    axialOperator c (b + slowPower h (n - 1) - dScale h)
      $ axialOperator c (b + slowPower h (n - 1)) $ F $ n - 1
def shiftedBetaDiffusion :=
  SlowExpansionResidual.previous fun k ↦ axialOperator c (slowOrder h k - 1 - D h)
    $ axialOperator c (slowOrder h k - 1) $ F k
def radialSource k :=
  radialSourceWith h k (squaredRadius R U) (realConstant R U 2) (realConstant R U 4)
    (realConstant R U (1 / 2) * ·) id (radialDerivative c)
    (timeOperator c) (axialOperator c) (shiftedBetaDiffusion c beta) u beta
def previousRadialSource := SlowExpansionResidual.previous $ radialSource c u beta
def tangentialSource (α p)
    (f u beta : ℕ → AxisFunction R U) n :=
  (∑ i ∈ range $ n - 1,
    (beta (i + 1) * (squaredRadius R U * radialDerivative c (f $ n - (i + 1)) +
      realConstant R U α * f (n - (i + 1))) + u (i + 1) *
      axialOperator c (p + slowPower h (n - (i + 1))) (f $ n - (i + 1)))) -
    priorDiffusion c p f n
def pressureProduct :=
  ∑ i ∈ range $ n - 1, phi (i + 1) * phi (n - (i + 1))
def sourceFunctions : Fin 11 → AxisFunction R U :=
  ![phi 0, radialDerivative c $ phi 0, parameterDerivative c $ phi 0,
    u 0, radialDerivative c $ u 0, parameterDerivative c $ u 0, beta 0,
    tangentialSource c 1 (angularPower h) phi u beta n,
    tangentialSource c 0 (axialPower h) u u beta n, pressureProduct phi n,
    previousRadialSource c u beta n]
def sourceData : CoefficientData :=
  fun i ↦ complexProfile $ sourceFunctions c phi u beta n i
theorem sourceData_regular :
    LowerInputRegularity R U h $ sourceData c phi u beta n := by
  use fun i ↦ ?_, fun r hr i ↦ ?_, c.denominator
  all_goals simp only [radialDomain, ball_eq_Ioo, zero_sub, zero_add] at *
  exact (AxisFunction.smooth _).congr fun p hp ↦ complexProfile_square _ hp.1 hp.2
  exact (holomorphic (Subtype.prop _) r hr).congr fun _ ↦ complexProfile_square _ hr
end
def betaOperator n u k :=
  (realConstant R U 2 * parameter R U *
      realConstant R U (a h - slowPower h n) * u -
    realConstant R U 2 * parameter R U *
      realConstant R U (dScale h + slowPower h n) * k -
    (1 - parameter R U ^ 2) * (parameterDerivative c u + parameterDerivative c k)) *
    inverseDenominator c
theorem betaOperator_value n u k (hX : X ∈ Ioo 0 (R ^ 2)) (heta : ↑eta ∈ U) :
    complexProfile (betaOperator c n u k) (X, eta) =
      newBeta h n (profile u) (profile k) (X, eta) := by
  unfold betaOperator newBeta betaValue actualJet edge
  simp [parameterDerivative_value c.positive _ hX heta, ell]
  simp [complexProfile_real c.positive _ hX heta]
  grind
open CoordinateAlgebra in
theorem operator_value (hX : X ∈ Ioo 0 (R ^ 2)) (heta : ↑eta ∈ U) b F :
    complexProfile (timeOperator c b F) (X, eta) = T h b (profile F) (X, eta) ∧
    complexProfile (axialOperator c b F) (X, eta) = Z h b (profile F) (X, eta) := by
  unfold timeOperator axialOperator T Z timeCoeff axialCoeff CoordinateAlgebra.L CoordinateAlgebra.D CoordinateAlgebra.d
  norm_num [hX.1.le,
    complexProfile_real c.positive F hX heta,
    radialDerivative_value c.positive F hX heta,
    parameterDerivative_value c.positive F hX heta,
    ell, div_eq_mul_inv]
abbrev Coefficient R U := Fin 5 → AxisFunction R U
def makeBase (phi u average pressure : AxisFunction R U) : Coefficient R U :=
  ![phi, u, average - u, pressure, betaOperator c 0 u $ average - u]
variable (hS : 0 < S) (hSR : S < R) (C : ℝ) (n) (F : ℕ → Coefficient R U)
def stepRaw :=
  positiveSolution hS.le h
    ↑(slowPower h n) C
    $ sourceData c (F · 0) (F · 1) (F · 4) n
open VolterraCore Matrix Function ContDiffOn Fin IsSymmetricIntegralSolution
section
variable (i : Fin 6) (hi : i.val < 4)
include hi
def stepComponent := by
  let W := stepRaw c hS C n F
  have hdata := sourceData_regular c (F · 0) (F · 1) (F · 4) n
  exact symmetrize c c.conjugate (fun p ↦ W p.1 p.2 i) (by
      unfold W stepRaw
      simpa [ball_eq_Ioo] using positiveSolution_jointly_smooth hS.le hSR c
        _ _ hdata i) (fun r hr ↦ parameter_holomorphic (positiveSolution_spec hS.le hSR c _ _ hdata) r (Ioo_subset_Icc_self hr) i)
    fun z hz r hr ↦ by
      unfold W stepRaw
      simpa [paritySign, hi] using congrFun (positiveSolution_parity hS.le _ _ $ Ioo_subset_Icc_self hr) i
attribute [local simp] stepComponent symmetrize realSymmetrization
theorem stepComponent_profile :
    profile (stepComponent c hS hSR C n F i hi) = xProfile (stepRaw c hS C n F) i := by
  ext
  unfold profile
  simp
  rfl
theorem stepComponent_axis_zero (hz : z ∈ U) :
    stepComponent c hS hSR C n F i hi (0, z) = 0 := by
  simp [stepRaw, axis_zero $ positiveSolution_spec hS.le hSR c.open_set _ _ $ sourceData_regular .., hz, c.conjugate z hz]
end
def step :=
  let u := stepComponent c hS hSR C n F 1 $ by decide
  let k := stepComponent c hS hSR C n F 2 $ by decide
  ![stepComponent c hS hSR C n F 0 $ by decide, u, k, stepComponent c hS hSR C n F 3 $ by decide, betaOperator (c.restrict hS) n u k]
attribute [local simp] exponent equationRHS matrixAction A0 A1 forcing dotProduct actualJet sourceField forall_fin_succ parameterDeriv
theorem step_expanded (hX : X ∈ Ioo 0 (S ^ 2)) (heta : ↑eta ∈ U) :
    let w := (X, eta)
    let J i := actualJet (profile $ step c hS hSR C n F i) w
    let p k j := profile $ F j k
    let P j := actualJet (p 0 j) w
    let Q j := actualJet (p 1 j) w
    let B j := p 4 j w
    ExpandedEquations h C eta ⟨P 0, Q 0, B 0⟩
      ⟨lowerConvolution n (angularConvection h eta X P Q B) - precedingDiffusion h (angularPower h) (p 0) n w,
        lowerConvolution n (axialConvection h eta X Q B) - precedingDiffusion h (axialPower h) (p 1) n w,
        lowerConvolution n fun i j ↦ (P i).value * (P j).value, previousOmegaDivX h (p 1) (p 4) n w⟩ (slowPower h n) X
      (J 0) (J 1) (J 2) $ J 3 := by
  rcases id c with ⟨h0, hU⟩
  have key G (hF : LowerInputRegularity R U h G) b s (lam : ℝ) :
      let W := positiveSolution hS.le h lam C G
      (∀ {i r}, i < 4 → r ∈ Ioo 0 S → SmAt (xProfile W i) (r ^ 2, eta)) → coefficientBase G X eta = ⟨⟨b.phi.value, b.phi.radial, 0, b.phi.parameter⟩, ⟨b.axial.value, b.axial.radial, 0, b.axial.parameter⟩, b.beta⟩ → coefficientSource G X eta = ⟨s.angular, s.axial, s.pressureProduct, s.omegaQuotient⟩ →
      let J i := actualJet (xProfile W i) (X, eta)
      ExpandedEquations h C eta b s lam X (J 0) (J 1) (J 2) $ J 3 := by
    obtain ⟨r, hr, rfl⟩ : ∃ r ∈ Ioo 0 S, r ^ 2 = X := ⟨_, by simpa [sqrt_lt' hS] using hX, sq_sqrt hX.1.le⟩
    intro W hcd hb hs J
    have hP : IsSymmetricIntegralSolution S U _ _ _ W := positiveSolution_spec hS.le hSR hU lam C hF
    have hdt := hF.smooth lam C hSR.le
    have hW := positiveSolution_jointly_smooth hS.le hSR hU lam C hF
    have hsq i {eta r} (hr : r ∈ Ioo 0 S) :
        xProfile W i (r ^ 2, eta) = re (W r eta i) := by
      unfold xProfile descend realRadialComponent
      simp [hr.1.le]
    have hc {r} (hr : r ∈ Ioo 0 S) i :
        deriv (fun s ↦ re $ W s eta i) r + exponent i / r * re (W r eta i) = re (equationRHS (coefficient0 h lam C G) (coefficient1 h G) (sourceField h C G) W r eta i) := by
      have hr' : r ∈ radialDomain S := by
        simp [abs_lt]
        grind
      have heq s hs := congrFun (integral_equation hP s (radialDomain_subset_Icc hs) eta heta) i
      have hd := (regularPrimitive_hasDerivAt_on hr' _ $ ((hdt.forcing i).add $ (sum fun j _ ↦ (hdt.zeroth i j).mul $ hW j).add $ sum fun j _ ↦
            (hdt.first i j).mul $ complexPartial_contDiffOn isOpen_ball hU (hW j) fun s hs ↦ parameter_holomorphic hP s (radialDomain_subset_Icc hs) j).continuousOn.comp
            (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ mk_mem_prod hs heta).2.congr_of_eventuallyEq $ eventually_of_mem (isOpen_ball.mem_nhds hr') heq
      erw [(reCLM.hasFDerivAt.comp_hasDerivAt r hd).deriv]
      simp [heq r hr', radialInverse, regularPrimitive, comp_def, mulVec, complexPartial, ← ofReal_def]
      grind
    set PV := fun r i ↦ if i < 4 then xProfile W i (r ^ 2, eta) else 2 * r * partialX (xProfile W $ i - 4) (r ^ 2, eta)
    have hvec i {r} (hr : r ∈ Ioo 0 S) : PV r i = re (W r eta i) := by
      have := hc hr $ i - 4
      fin_cases i
      any_goals exact hsq _ hr
      all_goals
        refine (hasDerivAt_squareProfile $ (hcd (by decide) hr).diffAt).deriv.symm.trans $ (deriv_eq $ eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun _ ↦ hsq _).trans ?_
        simpa [coefficient0, coefficient1, sum_univ_succ] using this
    have hparam i (hi : i < 4) := (hasDerivAt_parameterProfile (hcd hi hr).diffAt).unique $ ((parameter_holomorphic hP r (by grind) i).differentiableAt_open hU heta).hasDerivAt.real_of_complex.congr_of_eventuallyEq $
      .of_forall fun v ↦ hsq i hr
    have := hc hr
    unfold ExpandedEquations timeValue betaValue J
    simp [coefficient0, coefficient1, PV, axialValue, hb, hs, sum_univ_succ, pressureSource, ← ofReal_one, ← ofReal_ofNat, ← ofReal_sub, ← ofReal_mul, ← ofReal_pow, ← fun i ↦ deriv_eq $ eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun _ ↦ hvec i, ← hparam, ← hvec _ hr, inverseSquare, ell, edge, a, dScale, angularPower, axialPower,
      fun hi ↦ (hasDerivAt_squareProfile (hcd hi hr).diffAt).deriv,
      fun hi ↦ (((hasDerivAt_id' r).const_mul 2).fun_mul $ hasDerivAt_squareProfile $ (partialX_contDiffAt $ (hcd hi hr).of_le $ nat_le_infty 2).differentiableAt_one).deriv] at this ⊢
    and_intros
    all_goals grind [hr.1.ne']
  simp [step, stepComponent_profile]
  replace hX : X ∈ Ioo 0 (R ^ 2) := Ioo_subset_Ioo_right (by gcongr) hX
  have hN := (isOpen_Ioo.prod $ hU.preimage continuous_ofReal).mem_nhds $ mk_mem_prod hX heta
  have hg G : profile (radialDerivative hU G) =ᶠ[_] partialX (profile G) := eventually_of_mem hN fun p hp ↦ congrArg re $ radialDerivative_value h0 _ hp.1 hp.2
  have hd F := eq_of_nhds (hg F)
  apply key _ $ sourceData_regular ..
  all_goals clear key
  exact fun hi hr ↦ stepComponent_profile c hS hSR C n F _ hi ▸ profile_contDiffAt hS hU _ (by grind [pow_pos, pow_lt_pow_left₀]) heta
  all_goals simp [coefficientBase, coefficientSource, sourceData, sourceFunctions, parameterDerivative_value h0 _ hX heta]
  simp_all [complexProfile_real h0]
  unfold previousRadialSource previousOmegaDivX radialSource omegaDivX tangentialSource pressureProduct lowerConvolution priorDiffusion angularConvection axialConvection shiftedBetaDiffusion shiftedAxialFactor
  and_intros
  all_goals rcases n with _ | _ | k
  all_goals simp [hX.1.le, operator_value c hX heta, ↓fun b1 b2 F ↦ (Z_congr_germ h b2 $ eventually_of_mem hN fun p hp ↦ congrArg re (operator_value c hp.1 hp.2 b1 F).2) ▸ (operator_value c hX heta b2 _).2, div_eq_inv_mul]
  all_goals simp_all [partialX, (hg _).fderiv_eq, mul_assoc, complexProfile_real h0]
  all_goals rfl
end
def radius core buffer (n : ℕ) :=
  core + buffer / ((n : ℝ) + 1)
section
variable {U h} (c : Domain (radius core buffer 0) U h) (hcore : 0 < core) (hbuffer : 0 < buffer) (C) (base : Coefficient (radius core buffer 0) U)
include hbuffer in
theorem core_lt_radius n :
    core < radius core buffer n := lt_add_of_pos_right _ $ by positivity
include hcore hbuffer in
theorem radius_pos n :
    0 < radius core buffer n := by
  unfold radius
  positivity
include hbuffer in
theorem radius_succ_lt {n} :
    radius core buffer (n + 1) < radius core buffer n := by
  unfold radius
  bound
def lowerHistory n (previous : ∀ j, j < n → Coefficient (radius core buffer j) U)
 :=
  fun j ↦ if hj : j < n then
    fun i ↦ restrict (antitone_nat_of_succ_le (fun _ ↦ (radius_succ_lt hbuffer).le) (by omega : j ≤ n - 1)) $ previous j hj i
  else 0
def recursionStep :
    ∀ n, (∀ j, j < n → Coefficient (radius core buffer j) U) → Coefficient (radius core buffer n) U
  | 0, _ => base
  | n + 1, previous => step (c.restrict $ radius_pos hcore hbuffer n)
      (radius_pos hcore hbuffer $ n + 1) (radius_succ_lt hbuffer) C (n + 1)
      $ lowerHistory hbuffer (n + 1) previous
def hierarchy n :=
  Nat.lt_wfRel.wf.fix (recursionStep c hcore hbuffer C base) n
def sequence n :=
  fun i ↦ restrict (core_lt_radius hbuffer n).le $ hierarchy c hcore hbuffer C base n i
variable {c hcore hbuffer C base}
theorem hierarchy_succ n i :
    let m := n + 1
    profile (sequence c hcore hbuffer C base m i) =
      profile (step (c.restrict $ radius_pos hcore hbuffer n)
        (radius_pos hcore hbuffer m) (radius_succ_lt hbuffer) C m
        (lowerHistory hbuffer m fun j _ ↦ hierarchy c hcore hbuffer C base j) i) := by
  intro m
  unfold sequence hierarchy
  rw [fix_eq]
  rfl
def OrderEquations {R U} h C (A : ℕ → Coefficient R U)
    n w :=
  PositiveOrderEquations h C w.2 w.1 n
    (fun j ↦ actualJet (profile $ A j 0) w)
    (fun j ↦ actualJet (profile $ A j 1) w)
    (fun j ↦ profile (A j 4) w)
    (actualJet (profile $ A n 2) w)
    (actualJet (profile $ A n 3) w)
    (precedingDiffusion h (angularPower h) (profile $ A · 0) n w)
    (precedingDiffusion h (axialPower h) (profile $ A · 1) n w)
    $ previousOmegaDivX h (profile $ A · 1) (profile $ A · 4) n w
variable {n} (hn : 0 < n)
include hn
theorem sequence_axis_zero (hz : z ∈ U) : sequence c hcore hbuffer C base n i (0, z) = 0 := by
  have hd {R} (F : AxisFunction R U) (hF : ∀ z ∈ U, F (0, z) = 0) : parameterDerivative c F (0, z) = 0 :=
    (deriv_eq $ eventually_of_mem (c.open_set.mem_nhds hz) hF).trans $ deriv_const z 0
  cases n
  omega
  unfold sequence restrict hierarchy
  rw [fix_eq]
  unfold recursionStep step betaOperator
  fin_cases i
  all_goals simp +contextual [stepComponent_axis_zero, hz, hd]
variable (hX : X ∈ Ioo 0 (core ^ 2)) (heta : ↑eta ∈ U)
include hX heta
theorem sequence_beta :
    let A := sequence c hcore hbuffer C base n
    profile (A 4) (X, eta) = newBeta h n (profile $ A 1) (profile $ A 2) (X, eta) := by
  cases n
  omega
  simp [hierarchy_succ]
  exact congrArg re $ betaOperator_value _ _ _ _ (Ioo_subset_Ioo_right (by
    gcongr
    grind [core_lt_radius]) hX) heta
theorem sequence_positive_order : OrderEquations h C (sequence c hcore hbuffer C base) n (X, eta) := by
  rcases n with _ | m
  omega
  let H := lowerHistory hbuffer (m + 1) fun j _ ↦ hierarchy c hcore hbuffer C base j
  have hH j (hj : j < m + 1) i : profile (H j i) = profile (sequence c hcore hbuffer C base j i) := by
    simp [H, lowerHistory, hj]
    rfl
  have hout := step_expanded (c.restrict $ radius_pos hcore hbuffer m) (radius_pos hcore hbuffer _) (radius_succ_lt hbuffer) C (m + 1) H (Ioo_subset_Ioo_right (by
    gcongr
    grind [core_lt_radius]) hX) heta
  unfold ExpandedEquations OrderEquations PositiveOrderEquations pressureSource angularConvection axialConvection previousOmegaDivX omegaDivX shiftedAxialFactor precedingDiffusion H at *
  cases m
  all_goals simp (disch := omega) [hH, ← hierarchy_succ, convolution_split hn, slowPower, sequence_beta hn hX heta, newBeta, lowerConvolution, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range] at hout ⊢
  all_goals grind
end
structure LocalHierarchy R U h C
    (base : Fin 5 → InnerProfile) where
  coefficients : ℕ → Coefficient R U
  starts : ∀ i, profile (coefficients 0 i) = base i
  zero_axis : ∀ n, 0 < n → ∀ i, ∀ z ∈ U, coefficients n i (0, z) = 0
  beta : ∀ n, 0 < n → ∀ X ∈ Ioo 0 $ R ^ 2, ∀ eta, ↑eta ∈ U →
    profile (coefficients n 4) (X, eta) = newBeta h n
      (profile $ coefficients n 1) (profile $ coefficients n 2) (X, eta)
  equations : ∀ n, 0 < n → ∀ X ∈ Ioo 0 $ R ^ 2, ∀ eta, ↑eta ∈ U →
    OrderEquations h C coefficients n (X, eta)
  average : ∀ n, 0 < n → ∀ X ∈ Ico 0 $ R ^ 2, ∀ eta, ↑eta ∈ U →
    average (profile $ coefficients n 1) (X, eta) =
      profile (coefficients n 1) (X, eta) + profile (coefficients n 2) (X, eta)
def buildLocalHierarchy {U core buffer h}
    (c : Domain (radius core buffer 0) U h) (hcore : 0 < core) (hbuffer : 0 < buffer)
    C (base : Coefficient (radius core buffer 0) U) :
    LocalHierarchy core U h C fun i ↦ profile $ base i where
  coefficients := sequence c hcore hbuffer C base
  starts _ := by
    unfold sequence hierarchy
    rw [fix_eq]
    rfl
  zero_axis _ hn _ _ := sequence_axis_zero hn
  beta _ hn _ hX _ := sequence_beta hn hX
  equations _ hn _ hX _ := sequence_positive_order hn hX
  average n hn X hX eta heta := by
    choose h1 h2 using hX
    set A := sequence c hcore hbuffer C base
    rcases h1.eq_or_lt with rfl | hX0
    simp [average_at_axis, profile, A, sequence_axis_zero hn heta]
    have hc F := (profile_smooth hcore c (F := F)).continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        fun Y hY ↦ ⟨Icc_subset_Ico_right h2 hY, heta⟩
    have := (primitive_eq_mul_average _ (X, eta)).symm.trans $ integral_eq_sub_of_hasDerivAt_of_le h1
      (continuousOn_id.fun_mul $ (hc $ A n 1).fun_add $ hc $ A n 2)
      (fun Y hY ↦ by
        replace hY := Ioo_subset_Ioo_right h2.le hY
        have hd F := partialX_hasDerivAt (profile_contDiffAt hcore c F hY heta).diffAt
        convert! (hasDerivAt_id Y).fun_mul $ (hd _).fun_add $ hd _ using 1
        have := (sequence_positive_order hn hY heta : OrderEquations h C A n _).1
        simp [actualJet] at this ⊢
        linarith) $ (hc $ A n 1).intervalIntegrable_of_Icc h1
    grind
end SlowRecursion
open Function FiveRowRank PositiveAxisSystem
-- === NavierStokes.LeadingStress ===
namespace LeadingStress
open CoordinateAlgebra ProfileHistories SlowExpansionResidual
open SimilarityProfile hiding L
variable {Ω} (P : Profiles Ω) {p : PhysicalPoint} (h) (w : Point)
def theta :=
  P.f w * w.1 * P.angularLag h w / L h w.2 + 2 * w.1 * partialX P.f w
def axial :=
  sqrt (2 * w.1) * (partialX P.U w + P.axialLag h w / (2 * L h w.2))
def radialDivergence k S
    p :=
  sqrt (2 * p.2.1) * partialS S p +
    k * S p / sqrt (2 * p.2.1)
variable {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (k) {S : InnerPoint → ℝ} (hp : p.1 < 1)
include hh hh1 hp
theorem physical_radius :
    sqrt (2 * p.2.1) = q h p ^ (1 / 2 : ℝ) *
      sqrt (2 * (inner h p).1) := by
  rw [← q_mul_X hh hh1 hp, mul_left_comm, sqrt_mul (q_pos hh hh1 hp).le, sqrt_eq_rpow]
theorem inner_X_pos (hs : 0 < p.2.1) :
    0 < (inner h p).1 := div_pos hs $ q_pos hh hh1 hp
theorem radialDivergence_pullback (hS : DfAt S $ inner h p) :
    radialDivergence k (pullback h b S) p = q h p ^ (b - 1 / 2) *
      (sqrt (2 * (inner h p).1) * partialX S (inner h p) +
        k * S (inner h p) / sqrt (2 * (inner h p).1)) := by
  unfold radialDivergence
  simp only [partialS_pullback hh hh1 hp hS, physical_radius hh hh1 hp, pullback, rpow_sub $ q_pos hh hh1 hp, rpow_one, ← sqrt_eq_rpow]
  grind
end LeadingStress
-- === NavierStokes.PositiveOrderMoments ===
namespace PositiveOrderMoments
open LocalizedMomentRepair ProfileHistories Finset TerminalCompensation
variable {B R : ℝ} {n} {w : R2} (hn : 0 < n)
abbrev Profile := Rfn
abbrev History := ℕ → Profile
abbrev Debt := Fin 5 → ℝ
def cauchy n (u v : History) R :=
  convolution n fun i j ↦ u i R * v j R
section
variable (n u e omega)
def pressureGradient e (omega : Profile) R :=
  (cauchy n e e R - omega R) / R
def rowDensity (R : ℝ) : Debt :=
  ![R * u n R, R ^ 2 * e n R, pressureGradient n e omega R,
    R ^ 2 * cauchy n u e R,
    R * cauchy n u u R - R ^ 2 / 2 * pressureGradient n e omega R]
def positiveIntegral (f : Profile) := ∫ R in Ioi 0, f R
def moments :=
  fun i ↦ positiveIntegral fun R ↦ rowDensity n u e omega R i
end
def axialDebt A (d : Debt) := ![d 0, d 3 / A]
def angularDebt A (d : Debt) :=
  ![d 1, d 2 / 2 / A, -d 4 / A]
abbrev repairU lam A a b d :=
  repair (axialPowers lam) (cellLower a b) (cellUpper a b) $ axialDebt A d
abbrev repairE lam A a b d :=
  repair ((· + 1) ∘ angularPowers lam) (cellLower a b) (cellUpper a b) $ angularDebt A d
attribute [local simp] axialPowers axialDebt angularPowers angularDebt rowDensity pressureGradient MeasureTheory.integral_const_mul MeasureTheory.integral_neg Fin.forall_fin_succ cauchy sum_range
section
variable {a b : ℝ} (hab : a < b)
include hab
theorem repair_zero (hR : R ∉ Ioo a b) : repair p (cellLower a b) (cellUpper a b) d R = 0 :=
  image_eq_zero_of_notMem_tsupport fun h ↦ hR $ cell_union_subset hab $ repair_tsupport_subset_open (cell_lower_lt_upper hab) h
include hn in
theorem moments_repair d u e omega (hlam : 0 < lam) (hA : A ≠ 0) (ha : 0 < a)
    (hu : ∀ R ∈ Ioo a b, u 0 R = 0)
    (he : ∀ R ∈ Ioo a b, e 0 R = background lam A R)
    (hint : ∀ i, IntegrableOn (rowDensity n u e omega · i) $ Ioi 0) :
    moments n (update u n (u n + repairU lam A a b d))
      (update e n (e n + fun R ↦ R * repairE lam A a b d R)) omega = moments n u e omega + d := by
  have hU := repair_exact (d := axialDebt A d) (axialPowers_injective lam hlam)
    (cell_positive ha hab) (cell_lower_lt_upper hab) $ cell_separated hab
  have hE := repair_exact (d := angularDebt A d) ((add_left_injective 1).comp $ angularPowers_injective lam hlam)
    (cell_positive ha hab) (cell_lower_lt_upper hab) $ cell_separated hab
  have key du de (hd : ∀ R ∉ Ioo a b, du R = 0 ∧ de R = 0) R : rowDensity n (update u n $ u n + du) (update e n $ e n + fun R ↦ R * de R) omega R = rowDensity n u e omega R + ![1, 1, 2 * A, A, -A] * fun i ↦ R ^ ![1, 2 + 1, -2 - 2 * lam + 1, 1 - 2 * lam, -2 * lam + 1] i * ![du, de, de, du, de] i R := by
    ext i
    fin_cases i
    all_goals
      simp (disch := omega) [convolution_split, lowerConvolution]
      grind [pressure_weight, angular_weight, rpow_add_one, rpow_two]
  ext i
  unfold moments positiveIntegral
  simp [key _ _ fun R hR ↦ ⟨repair_zero hab hR, repair_zero hab hR⟩, -rowDensity]
  fin_cases i
  all_goals
    rw [integral_add (hint _) $ by exact ((weighted_integrable ⟨a, b, ha, hab⟩ _ (repair_contDiff ..).continuous fun R hR ↦ Ioo_subset_Icc_self $ not_imp_comm.1 (repair_zero hab) hR).const_mul _).integrableOn, add_right_inj, setIntegral_eq_integral_of_forall_compl_eq_zero fun R hR ↦ by simp (disch := grind) [repair_zero hab]]
    clear key hint
    simp_all
  all_goals field_simp
end
variable {f : Profile}
abbrev JointProfile := R2 → ℝ
abbrev JointHistory := ℕ → JointProfile
def slice (f : JointHistory) eta := fun j R ↦ f j (R, eta)
theorem positiveIntegral_eq_primitive (hB : 0 < B) (hR : B ≤ R) (hf : ∀ t, B ≤ t → f t = 0) : positiveIntegral f = ∫ t in 0..R, f t := by
  rw [integral_of_le (by linarith)]
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
  all_goals grind
section
variable (n u e) (omega : JointProfile)
def jointRowDensity
    (w : R2) := rowDensity n (slice u w.2) (slice e w.2) (fun R ↦ omega (R, w.2)) w.1
def jointPressureGradient
    (w : R2) := pressureGradient n (slice e w.2) (fun R ↦ omega (R, w.2)) w.1
def pressureHistory :=
  primitive $ jointPressureGradient n e omega
end
variable (u : JointProfile)
def weightedAxial w := w.1 * u w
def massHistory :=
  primitive $ weightedAxial u
def parameterMassHistory :=
  primitive $ parameterPartial $ weightedAxial u
def fluxHistory h lam u w :=
  (w.2 * w.1 ^ 2 * u w - 2 * w.2 * (dScale h + lam) * massHistory u w -
    edge w.2 * parameterMassHistory u w) / ell h w.2
def parameterDomain {S : Set ℝ} (hS : IsOpen S) : RadialDomain :=
  ⟨univ ×ˢ S, isOpen_univ.prod hS, by simp_all⟩
section
variable {S : Set ℝ} (hS : IsOpen S) {u : JointProfile} (hu : SmOn u (univ ×ˢ S)) (hw : w.2 ∈ S)
include hS hu hw
theorem pointSmooth : SmAt u w := hu.contDiffAt $ prod_mem_nhds univ_mem $ hS.mem_nhds hw
theorem weightedAxial_parameterPartial_on :
    parameterPartial (weightedAxial u) w =
      w.1 * parameterPartial u w := by
  unfold parameterPartial weightedAxial
  simp [fderiv_fst, fderiv_fun_mul differentiableAt_fst (pointSmooth hS hu hw).diffAt]
theorem massHistory_parameterPartial_on :
    parameterPartial (massHistory u) w = parameterMassHistory u w :=
  parameterPartial_primitive (D := parameterDomain hS)
    (contDiffOn_fst.mul hu) $ mk_mem_prod trivial hw
end
include hn in
theorem jointRowDensity_exterior u e omega w (hu : ∀ j, j ≤ n → u j w = 0) (he : ∀ j, 0 < j → j ≤ n → e j w = 0) (hw : omega w = 0) :
    jointRowDensity n u e omega w = 0 := by
  unfold jointRowDensity slice
  simp_all [PositiveAxisSystem.convolution, Fin.sum_univ_succ]

end PositiveOrderMoments
-- === NavierStokes.SlowStressSupport ===
namespace SlowStressSupport
open PositiveOrderMoments ProfileHistories SlowExpansionResidual Finset
abbrev Field := R2 → ℝ
abbrev History := ℕ → Field
def dr := radialPartial
def de := parameterPartial
section
variable (h b B) (S : Set ℝ) (m) (f : Field) (w eta)
abbrev region := (univ : Set ℝ) ×ˢ S
abbrev Smooth := SmOn f $ region S
def exterior :=
  ∀ eta ∈ S, ∀ R, B ≤ R → f (R, eta) = 0
def weighted := w.1 ^ m * f w
def moment :=
  ∫ R in 0..B, R ^ m * f (R, eta)
theorem moment_weighted_zero :
    moment B 0 (weighted m f) eta = moment B m f eta := by
  unfold moment weighted
  simp
def timeOp :=
  (-b * f w + dScale h * w.2 * de f w + w.1 / 2 * dr f w) /
    ell h w.2
def axialOp :=
  (2 * w.2 * b * f w + edge w.2 * de f w - w.2 * w.1 * dr f w) /
    ell h w.2
def axialOp2 :=
  axialOp h (b - dScale h) $ axialOp h b f
end
attribute [local simp] moment
variable {eta a : ℝ} {p g : Field} {S : Set ℝ}
section
variable (hS : IsOpen S) {f} (hf : Smooth S f)
section
include hf
theorem smooth_weighted m :
    Smooth S $ weighted m f := (contDiffOn_fst.pow m).mul hf
variable (heta : eta ∈ S)
include heta
theorem slice_smooth : Sm fun R ↦ f (R, eta) :=
  hf.comp_contDiff (by fun_prop) fun _ ↦ mk_mem_prod trivial heta
def slice_ii {B} := (slice_smooth hf heta).continuous.intervalIntegrable (μ := volume) 0 B
theorem moment_add (hg : Smooth S g) :
    moment B m (fun w ↦ f w + g w) eta = moment B m f eta + moment B m g eta := by
  simp [mul_add]
  exact integral_add (slice_ii (smooth_weighted hf m) heta) $ slice_ii (smooth_weighted hg m) heta
end
section
include hS hf
theorem smooth_dr :
    ContDiffOn ℝ ∞ (dr f) $ region S :=
  radialPartial_smooth (D := parameterDomain hS) hf
theorem smooth_de :
    ContDiffOn ℝ ∞ (de f) $ region S :=
  parameterPartial_smooth (D := parameterDomain hS) hf
theorem smooth_pr : Smooth S $ primitive f := primitive_smooth (D := parameterDomain hS) hf
theorem radial_hasDerivAt {R} (heta : eta ∈ S) : HasDerivAt (fun R ↦ f (R, eta)) (dr f (R, eta)) R :=
  radialPartial_hasDerivAt (D := parameterDomain hS)
    hf $ mk_mem_prod trivial heta
theorem parameter_hasDerivAt {w : R2} (hw : w.2 ∈ S) : HasDerivAt (fun eta ↦ f (w.1, eta)) (de f w) w.2 :=
  parameterPartial_hasDerivAt (D := parameterDomain hS)
    hf $ mk_mem_prod trivial hw
section
variable {B} (hs : exterior B S f) (h b)
include hs
theorem exterior_dr : exterior B S $ dr f := fun eta heta R hR ↦
  (uniqueDiffWithinAt_Ici R).eq_deriv _ (radial_hasDerivAt hS hf heta).hasDerivWithinAt $ (hasDerivWithinAt_const R _ 0).congr_of_mem (fun r hr ↦ hs eta heta r $ le_trans hR hr) self_mem_Ici
theorem exterior_de : exterior B S $ de f := fun eta heta R hR ↦
  (parameter_hasDerivAt hS hf heta).unique $ (hasDerivAt_const eta 0).congr_of_eventuallyEq $ eventually_of_mem (hS.mem_nhds heta) fun t ht ↦ hs t ht R hR
theorem exterior_axialOp : exterior B S $ axialOp h b f := by
  have := exterior_dr hS hf hs
  have := exterior_de hS hf hs
  simp_all [axialOp, exterior]
end
variable (h) {b B} (m)
section
variable (heta : eta ∈ S)
include heta
theorem moment_hasDerivAt :
    HasDerivAt (moment B m f) (moment B m (de f) eta) eta :=
  have h := smooth_weighted hf m
  (parameter_hasDerivAt hS (smooth_pr hS h) heta).congr_deriv $ (parameterPartial_primitive (D := parameterDomain hS) h $ mk_mem_prod trivial heta).trans $ integral_congr fun R _ ↦ (parameter_hasDerivAt hS h heta).unique $ (parameter_hasDerivAt hS hf heta).const_mul $ R ^ m
theorem moment_dr :
    moment B (m + 1) (dr f) eta = B ^ (m + 1) * f (B, eta) -
      (m + 1) * moment B m f eta := by
  simpa [mul_assoc] using integral_mul_deriv_eq_deriv_mul (fun R _ ↦ hasDerivAt_pow (m + 1) R) (fun R _ ↦ radial_hasDerivAt hS hf heta) (by simp) $ slice_ii (smooth_dr hS hf) heta
theorem moment_dr_boundary :
    moment B 0 (dr f) eta = f (B, eta) - f (0, eta) := by
  simpa using integral_eq_sub_of_hasDerivAt (fun R _ ↦ radial_hasDerivAt hS hf heta) $ slice_ii (smooth_dr hS hf) heta
theorem moment_linearOp c0 c1 c2 (hF : ∀ R, R ^ m * F (R, eta) = (c0 * weighted m f (R, eta) + c1 * weighted m (de f) (R, eta) + c2 * weighted (m + 1) (dr f) (R, eta)) / ell h eta := by
    intro
    delta axialOp timeOp weighted
    ring) :
    moment B m F eta =
      (c0 * moment B m f eta + c1 * moment B m (de f) eta +
        c2 * moment B (m + 1) (dr f) eta) / ell h eta := by
  have hI {g} (hg : Smooth S g) k c := (slice_ii (smooth_weighted hg k) heta (B := B)).const_mul c
  simp_all [integral_add ((hI hf m _).add $ hI (smooth_de hS hf) m _) $ hI (smooth_dr hS hf) _ _,
    integral_add (hI hf m _) $ hI (smooth_de hS hf) m _]
  rfl
theorem moment_axialOp :
    moment B m (axialOp h b f) eta =
      (2 * eta * b * moment B m f eta + edge eta * moment B m (de f) eta -
        eta * (B ^ (m + 1) * f (B, eta) - ↑(m + 1) * moment B m f eta)) /
        ell h eta := by
  rw [moment_linearOp hS hf h m heta (2 * eta * b) (edge eta) (-eta), moment_dr hS hf m heta]
  grind
end
variable (hb : ∀ eta ∈ S, f (B, eta) = 0) (hm : ∀ eta ∈ S, moment B m f eta = 0) (heta : eta ∈ S)
include hb hm heta
theorem moment_axialOp_zero :
    moment B m (axialOp h b f) eta = 0 := by
  simp_all [-moment, moment_axialOp hS hf h m, (moment_hasDerivAt hS hf m heta).unique $ (hasDerivAt_const eta 0).congr_of_eventuallyEq $ eventually_of_mem (hS.mem_nhds heta) hm]
theorem moment_timeOp_zero :
    moment B m (timeOp h b f) eta = 0 := by
  rw [moment_linearOp hS hf h m heta (-b) (dScale h * eta) (1 / 2),
    moment_dr hS hf m heta, hb eta heta, hm eta heta, (moment_hasDerivAt hS hf m heta).unique $ (hasDerivAt_const eta 0).congr_of_eventuallyEq $ eventually_of_mem (hS.mem_nhds heta) hm]
  ring
end
variable (h n) (v u : History)
def orderExponent :=
  -PositiveAxisSystem.a h + slowOrder h n
def pressureExponent :=
  -2 * PositiveAxisSystem.a h + slowOrder h n
def conv (u v : History) w :=
  ∑ i ∈ range (n + 1), u i w * v (n - i) w

def angularViscousFlux (e : Field) (w : R2) :=
  w.1 ^ 2 * dr e w - w.1 * e w
def axialViscousFlux (u : Field) (w : R2) := w.1 * dr u w
def angularDensity (e : History) w :=
  w.1 ^ 2 * timeOp h (orderExponent h n) (e n) w +
    dr (weighted 1 $ conv n v e) w +
    w.1 ^ 2 * axialOp h (pressureExponent h n) (conv n u e) w -
    dr (angularViscousFlux $ e n) w -
    w.1 ^ 2 * axialOp2 h (orderExponent h $ n - 1) (e $ n - 1) w
def axialDensity (p : Field) w :=
  w.1 * timeOp h (orderExponent h n) (u n) w + dr (conv n v u) w +
    w.1 * axialOp h (pressureExponent h n) (fun p' ↦ conv n u u p' + p p') w -
    dr (axialViscousFlux $ u n) w -
    w.1 * axialOp2 h (orderExponent h $ n - 1) (u $ n - 1) w
variable {n : ℕ} {u v : History}
section
variable (hu : ∀ j ≤ n, Smooth S $ u j) (hv : ∀ j ≤ n, Smooth S $ v j)
include hu hv
theorem smooth_conv :
    Smooth S $ conv n u v :=
  .sum fun j hj ↦ (hu j $ by grind).mul $ hv _ $ by omega
include hS
theorem dr_conv {w} (hw : w.2 ∈ S) :
    dr (conv n u v) w = ∑ j ∈ range (n + 1),
      (dr (u j) w * v (n - j) w + u j w * dr (v $ n - j) w) :=
  (radial_hasDerivAt hS (smooth_conv hu hv) hw).unique $ .fun_sum fun j hj ↦ (radial_hasDerivAt hS (hu j $ by grind) hw).mul
    $ radial_hasDerivAt hS (hv _ $ by omega) hw
theorem axialOp_conv
    h {w} (hw : w.2 ∈ S) :
    axialOp h (pressureExponent h n) (conv n u v) w =
      ∑ j ∈ range (n + 1),
        (axialOp h (orderExponent h j) (u j) w * v (n - j) w +
          u j w * axialOp h (orderExponent h $ n - j) (v $ n - j) w) := by
  unfold axialOp
  rw [(parameter_hasDerivAt hS (smooth_conv hu hv) hw).unique $ .fun_sum fun j hj ↦ (parameter_hasDerivAt hS (hu j $ by grind) hw).mul
        $ parameter_hasDerivAt hS (hv _ $ by omega) hw, dr_conv hS hu hv hw]
  unfold conv orderExponent pressureExponent slowOrder
  simp [mul_sum, ← sum_add_distrib, ← sum_sub_distrib, sum_div, sum_range, Fin.is_le]
  grind
end
include hS
attribute [local fun_prop] smooth_dr smooth_de
theorem smooth_angularViscousFlux {e} (he : Smooth S e) :
    Smooth S $ angularViscousFlux e := by
  unfold angularViscousFlux Smooth SmOn Field at *
  fun_prop (disch := assumption)
theorem smooth_axialViscousFlux {u} (hu : Smooth S u) :
    Smooth S $ axialViscousFlux u := contDiffOn_fst.mul $ smooth_dr hS hu
section
include hf
theorem axialOp_add (hg : Smooth S g) {w} h b
 (hw : w.2 ∈ S) :
    axialOp h b (fun p ↦ f p + g p) w = axialOp h b f w + axialOp h b g w := by
  unfold axialOp dr de radialPartial parameterPartial
  simp [fderiv_fun_add (pointSmooth hS hf hw).diffAt (pointSmooth hS hg hw).diffAt]
  ring
variable {b} (hell : ∀ eta ∈ S, ell h eta ≠ 0)
include hell
theorem smooth_axialOp : Smooth S $ axialOp h b f := by
  unfold axialOp edge ell Smooth SmOn Field at *
  fun_prop (disch := grind)
theorem smooth_timeOp : Smooth S $ timeOp h b f := by
  unfold timeOp ell Smooth SmOn Field at *
  fun_prop (disch := grind)
end
theorem repaired_moment_data
    {e : History} {omega : Field} (hu : ∀ j ≤ n, Smooth S $ u j)
    (hq : Smooth S $ jointPressureGradient n e omega)
    {B} (hB : 0 < B)
    (hs : ∀ eta ∈ S, ∀ R, B ≤ R → jointRowDensity n u e omega (R, eta) = 0)
    (hm : ∀ eta ∈ S, moments n (slice u eta)
      (slice e eta) (fun R ↦ omega (R, eta)) = 0)
 (heta : eta ∈ S) :
    moment B 1 (u n) eta = 0 ∧ moment B 2 (e n) eta = 0 ∧
      moment B 2 (conv n u e) eta = 0 ∧
      moment B 1 (fun w ↦ conv n u u w + pressureHistory n e omega w) eta = 0 := by
  have hP := smooth_pr hS hq
  have hr i := (positiveIntegral_eq_primitive hB le_rfl fun R hR ↦ congrFun (hs eta heta R hR) i).symm.trans $ congrFun (hm eta heta) i
  use (by simpa [jointRowDensity, rowDensity, slice] using hr 0), hr 1, hr 3
  have := (integral_sub (slice_ii (smooth_weighted (smooth_conv hu hu) 1) heta) $ (slice_ii (smooth_weighted (smooth_dr hS hP) 2) heta).const_mul $ 1 / 2).symm.trans $ (integral_congr fun R _ ↦ by
    simp [weighted, dr, radialPartial_primitive (D := parameterDomain  hS) hq $ mk_mem_prod trivial heta, jointRowDensity, rowDensity]
    ring!).trans $ hr 4
  have := moment_dr hS hP (B := B) 1 heta
  rw [pressureHistory, moment_add (smooth_conv hu hu) heta hP]
  have := hr 2
  simp_all [weighted, primitive, jointPressureGradient, jointRowDensity, rowDensity]
  linarith
end
theorem moment_five {f k l} (hf : Smooth S f) (hg : Smooth S g) (hk : Smooth S k) (hl : Smooth S l) (hp : Smooth S p) B m (heta : eta ∈ S) :
    moment B m (fun w ↦ f w + g w + k w - l w - p w) eta =
      moment B m f eta + moment B m g eta + moment B m k eta - moment B m l eta - moment B m p eta := by
  simp [sub_eq_add_neg, -moment]
  repeat rw [moment_add _ heta]
  simp
  all_goals
    unfold Smooth SmOn Field at *
    fun_prop
theorem exterior_conv_left {B n u v}
    (hu : ∀ j ≤ n, exterior B S $ u j) : exterior B S $ conv n u v := by
  intro eta heta R hR
  apply sum_eq_zero
  grind [exterior]
variable {F : Field} (m : ℕ)
section
variable (F : Field)
def stress (w : R2) :=
  if 0 < w.1 then -primitive F w / w.1 ^ m else 0
theorem stress_of_pos {w} (hw : 0 < w.1) :
    stress m F w = -primitive F w / w.1 ^ m := ite_eq_left hw
end
theorem stress_inner {R} (hinner : ∀ eta ∈ S, ∀ R ∈ Icc 0 a, F (R, eta) = 0) (hR : R ≤ a) (heta : eta ∈ S) : stress m F (R, eta) = 0 :=
  ite_eq_right_iff.2 fun hp ↦ by
    rw [primitive, integral_congr fun r hr ↦ hinner eta heta r $ by grind [Set.uIcc_of_le]]
    simp
variable (hS : IsOpen S) (hF : Smooth S F) (m : ℕ)
include hS hF
theorem primitive_stress_smoothAt {w} (hR : 0 < w.1) (heta : w.2 ∈ S) : SmAt (stress m F) w :=
  ((pointSmooth hS (smooth_pr hS hF) heta).neg.div (contDiffAt_fst.pow m) $ by positivity).congr_of_eventuallyEq $ eventually_of_mem (continuousAt_fst $ Ioi_mem_nhds hR) fun _ ↦ stress_of_pos m F
theorem stress_smooth (ha : 0 < a) (hinner : ∀ eta ∈ S, ∀ R ∈ Icc 0 a, F (R, eta) = 0) : Smooth S $ stress m F := fun w hw ↦ ContDiffAt.contDiffWithinAt $
  if hR : 0 < _ then primitive_stress_smoothAt hS hF m hR hw.2
  else contDiffAt_const.congr_of_eventuallyEq $ eventually_of_mem (prod_mem_nhds (Iio_mem_nhds $ by grind) $ hS.mem_nhds hw.2) fun p hp ↦ stress_inner m hinner hp.1.le hp.2

end SlowStressSupport
-- === NavierStokes.SlowResidualMatching ===
namespace SlowResidualMatching
open CoordinateAlgebra AxisymmetricResidual Finset LeadingStress Nat SlowRecursion SlowExpansionResidual AxisymmetricFields ProfileHistories Sum PositiveOrderMoments LocalHierarchy SlowProfiles
open SimilarityProfile hiding D L
open AxisSourceRegularity hiding Z2 slowOrder
open SlowStressSupport hiding pressureExponent
def ofBeta (phi axial beta pressure : ℕ → InnerProfile) : SlowProfiles :=
  ⟨phi, axial, fun n ↦ axisFactor $ beta n, pressure⟩
variable {eta} {w : InnerPoint} {F E : InnerProfile} {p : PhysicalPoint}
def hierarchyProfiles {R U h C base} (A : LocalHierarchy R U h C base) :=
  ofBeta (profile $ coefficients A · 0)
    (profile $ coefficients A · 1)
    (profile $ coefficients A · 4)
    (profile $ coefficients A · 3)
theorem convolution_eq_positiveAxis F n :
    convolution F n = convolution n F := sum_antidiagonal_eq_sum_range_succ F n

theorem omegaCoefficient_eq_omega h f n w :
    omegaCoefficient h f n w = omega h f.axial f.flux n w := by
  unfold omegaCoefficient transportCoefficient recurrence transportLinear transportPair omega shiftedAxial SlowExpansionResidual.convolution slowOrder AxisSourceRegularity.slowOrder Z2 AxisSourceRegularity.Z2
  cases n
  all_goals
    simp
    grind
theorem partialX_congr_germ {f g} (hfg : GermEq w f g) : partialX f =ᶠ[𝓝 w] partialX g := by
  filter_upwards [hfg.eventuallyEq_nhds] with y hy
  simp [partialX, hy.fderiv_eq]
section
variable (h b : ℝ) {f g : InnerProfile} (hfg : GermEq w f g)
include hfg
theorem Z_congr_germ : Z h b f =ᶠ[𝓝 w] Z h b g :=
  hfg.eventuallyEq_nhds.mono fun _ ↦ AxisSourceRegularity.Z_congr_germ h b
theorem Z2_congr_germ : Z2 h b f w = Z2 h b g w :=
  AxisSourceRegularity.Z_congr_germ h _ $ Z_congr_germ h b hfg
variable {b}
theorem axialOp_congr_germ : axialOp h b f w = axialOp h b g w := by
  unfold axialOp dr de radialPartial parameterPartial
  simp [eq_of_nhds hfg, hfg.fderiv_eq]
end
section
variable {h} {f g : SlowProfiles} {n} (hv : ∀ j ≤ n, flux f j =ᶠ[𝓝 w] flux g j) (hu : ∀ j ≤ n, axial f j =ᶠ[𝓝 w] axial g j)
include hv hu
theorem transportCoefficient_congr_germ (hf : ∀ j ≤ n, GermEq w (v j) (v' j)) (hs : s n w = s' n w) :
    transportCoefficient h e α m f.flux f.axial v s n w =
      transportCoefficient h e α m g.flux g.axial v' s' n w := by
  unfold transportCoefficient recurrence transportLinear transportPair T Z partialEta
  congr 1
  have h := hf n le_rfl
  simp_all [partialX, eq_of_nhds h, h.fderiv_eq, (partialX_congr_germ h).fderiv_eq]
  apply sum_congr rfl
  simp
  intro i j hij
  have h := hf j $ by omega
  simp [eq_of_nhds (hv i $ by omega), eq_of_nhds (hu i $ by omega),
      eq_of_nhds h, h.fderiv_eq]
  cases n
  rfl
  exact Z2_congr_germ h _ $ hf _ $ le_succ _
variable (h n)
theorem angularCoefficient_congr_germ
    (hf : ∀ j ≤ n, phi f j =ᶠ[𝓝 w] phi g j) :
    angularCoefficient h f n w = angularCoefficient h g n w :=
  transportCoefficient_congr_germ hv hu hf rfl
theorem axialCoefficient_congr_germ
    (hp : pressure f n =ᶠ[𝓝 w] pressure g n) :
    axialCoefficient h f n w = axialCoefficient h g n w :=
  transportCoefficient_congr_germ hv hu hu
    $ AxisSourceRegularity.Z_congr_germ h _ hp
theorem omegaCoefficient_congr_germ :
    omegaCoefficient h f n w = omegaCoefficient h g n w :=
  transportCoefficient_congr_germ hv hu hv rfl
end
theorem slowOrder_mono {h} (hh : 0 < h) : Monotone $ slowOrder h := fun i j hij ↦ by
  unfold slowOrder
  gcongr
variable (N h C f n)
def transportKernel e α (v u f : ℕ → InnerProfile)
    w :=
  transportPair w.1 α (v · w) (u · w) (f · w)
    (fun j ↦ partialX (f j) w) fun j ↦ Z h (e + slowOrder h j) (f j) w
def radiusPoint (w : InnerPoint) := (w.1 ^ 2 / 2, w.2)
def fromRadius (F : InnerProfile) (w : InnerPoint) :=
  F (sqrt $ 2 * w.1, w.2)
def toRadius (f : InnerProfile) w := f $ radiusPoint w
def swirlRadius w :=
  w.1 / C * toRadius f w
section
variable (hX : 0 < w.1)
include hX
theorem fromRadius_smoothAt
    (hF : SmAt F (sqrt $ 2 * w.1, w.2)) :
    SmAt (fromRadius F) w :=
  hF.comp w $ by fun_prop (disch := positivity)
theorem partialX_fromRadius
    (hF : DfAt F (sqrt $ 2 * w.1, w.2)) :
    partialX (fromRadius F) w =
      partialX F (sqrt $ 2 * w.1, w.2) / sqrt (2 * w.1) := by
  apply ((partialX_hasDerivAt $ hF.comp w $ by fun_prop (disch := positivity)).unique $ hF.hasFDerivAt.comp_hasDerivAt w.1 $ ((hasDerivAt_sqrt $ by positivity).comp _ $ hasDerivAt_const_mul 2).prodMk $ hasDerivAt_const _ _).trans
  simp [SimilarityProfile.fderiv_inner_apply]
  ring
end
theorem primitive_stress_radial_identity (hS : IsOpen S) (hF : Smooth S F) m (hR : 0 < w.1) (heta : w.2 ∈ S) :
    ↑m * w.1 ^ (m - 1) * stress m F w +
      w.1 ^ m * partialX (stress m F) w = -F w := by
  simpa using ((hasDerivAt_pow m _).fun_mul $ partialX_hasDerivAt $ (primitive_stress_smoothAt hS hF m hR heta).diffAt).unique $ (primitive_hasDerivAt (D := parameterDomain hS) hF $ mk_mem_prod trivial heta).fun_neg.congr_of_eventuallyEq $ by
    filter_upwards [Ioi_mem_nhds hR] with r hr
    unfold stress
    simp_all
    field_simp
def thetaDensity w :=
  w.1 ^ 3 / C * angularCoefficient h f n (radiusPoint w)
def zDensity w :=
  w.1 * axialCoefficient h f n (radiusPoint w)
def thetaStress :=
  fromRadius $ stress 2 $ thetaDensity h C f n
def zStress :=
  fromRadius $ stress 1 $ zDensity h f n
theorem radialDivergence_sum {ι s k} {F : ι → PhysicalProfile} (hF : ∀ i ∈ s, DfAt (F i) p) :
    radialDivergence k (fun y ↦ ∑ i ∈ s, F i y) p =
      ∑ i ∈ s, radialDivergence k (F i) p := by
  unfold radialDivergence SimilarityProfile.partialS
  simp [derivativeAlong_sum _ hF, mul_sum, sum_div, sum_add_distrib]

def tangentialStressForce theta axial
    t x :=
  let r := sqrt $ 2 * radialEnergy x
  let a := radialDivergence 2 theta $ profilePoint t x
  pack (x 1 / r * a) (-x 0 / r * a) (-(radialDivergence 1 axial $ profilePoint t x))
theorem dr_eq : dr = partialX := rfl
section
variable (h b C : ℝ) {f : InnerProfile} (hf : DfAt f $ radiusPoint w)
include hf
theorem toRadius_differentiableAt : DfAt (toRadius f) w :=
  hf.comp w $ by
    unfold radiusPoint
    clear hf
    fun_prop
theorem partialX_toRadius :
    partialX (toRadius f) w = w.1 * partialX f (radiusPoint w) := by
  simpa [SimilarityProfile.fderiv_inner_apply, mul_comm] using (partialX_hasDerivAt $ toRadius_differentiableAt hf).unique $ hf.hasFDerivAt.comp_hasDerivAt w.1 $ ((hasDerivAt_pow 2 _).div_const 2).prodMk $ hasDerivAt_const _ _
theorem partialEta_toRadius :
    de (toRadius f) w = partialEta f (radiusPoint w) := (hasDerivAt_parameterProfile $ toRadius_differentiableAt hf).unique $ hasDerivAt_parameterProfile hf
attribute [local simp] radiusPoint toRadius ell L T timeCoeff dScale D Z axialCoeff edge d swirlRadius timeOp axialOp dr_eq
theorem partialX_swirlRadius :
    partialX (swirlRadius C f) w =
      f (radiusPoint w) / C + w.1 ^ 2 / C * partialX f (radiusPoint w) := by
  have := toRadius_differentiableAt hf
  apply ((partialX_hasDerivAt $ (differentiableAt_fst.mul_const C⁻¹).fun_mul this).unique $ ((hasDerivAt_id _).div_const C).mul $ partialX_hasDerivAt this).trans
  simp [partialX_toRadius hf]
  ring
theorem partialEta_swirlRadius :
    de (swirlRadius C f) w = w.1 / C * partialEta f (radiusPoint w) :=
  (hasDerivAt_parameterProfile $ (differentiableAt_fst.mul_const C⁻¹).fun_mul $ toRadius_differentiableAt hf).unique $ (hasDerivAt_parameterProfile hf).const_mul $ _ / C
theorem timeOp_toRadius :
    timeOp h b (toRadius f) w = T h b f (radiusPoint w) := by
  simp [partialX_toRadius hf, partialEta_toRadius hf]
  ring
theorem axialOp_toRadius :
    axialOp h b (toRadius f) w = Z h b f (radiusPoint w) := by
  simp [partialX_toRadius hf, partialEta_toRadius hf]
  ring
theorem timeOp_swirlRadius :
    timeOp h b (swirlRadius C f) w =
      w.1 / C * T h (b - 1 / 2) f (radiusPoint w) := by
  simp [partialX_swirlRadius C hf, partialEta_swirlRadius C hf]
  ring
theorem axialOp_swirlRadius :
    axialOp h b (swirlRadius C f) w =
      w.1 / C * Z h (b - 1 / 2) f (radiusPoint w) := by
  simp [partialX_swirlRadius C hf, partialEta_swirlRadius C hf]
  ring
end
section
variable {f : InnerProfile} (h b C : ℝ) (hf : ContDiffAt ℝ 2 f $ radiusPoint w)
include hf
theorem radius_eventually : ∀ᶠ y in 𝓝 w, DfAt f $ radiusPoint y :=
  (by
    unfold radiusPoint
    fun_prop : Continuous radiusPoint).continuousAt.eventually $ ev2 hf
theorem axialOp2_swirlRadius (hL : L h w.2 ≠ 0) :
    axialOp2 h b (swirlRadius C f) w =
      w.1 / C * Z2 h (b - 1 / 2) f (radiusPoint w) :=
  (axialOp_congr_germ h $ (radius_eventually hf).mono fun _ ↦ axialOp_swirlRadius h b C).trans $ (axialOp_swirlRadius h _ C (Z_smoothAt hf hL).differentiableAt_one).trans $ by
    rw [sub_right_comm]
    rfl
theorem partialXX_swirlRadius :
    partialX (partialX $ swirlRadius C f) w =
      3 * w.1 / C * partialX f (radiusPoint w) +
        w.1 ^ 3 / C * partialX (partialX f) (radiusPoint w) := by
  have hf' := hf.differentiableAt two_ne_zero
  have hfx := (partialX_contDiffAt hf).differentiableAt_one
  rw [eq_of_nhds (partialX_congr_germ $ (radius_eventually hf).mono fun _ ↦ partialX_swirlRadius C), (partialX_hasDerivAt $ by
    unfold DfAt InnerProfile radiusPoint at *
    fun_prop).unique $ ((partialX_hasDerivAt $ toRadius_differentiableAt hf').div_const C).fun_add $ ((hasDerivAt_pow 2 _).div_const C).fun_mul $ partialX_hasDerivAt $ toRadius_differentiableAt hfx, partialX_toRadius hf', partialX_toRadius hfx]
  unfold toRadius
  grind
theorem partialXX_toRadius :
    partialX (partialX $ toRadius f) w =
      partialX f (radiusPoint w) + w.1 ^ 2 * partialX (partialX f) (radiusPoint w) := by
  have hx := (partialX_contDiffAt hf).differentiableAt_one
  simp [eq_of_nhds (partialX_congr_germ (g := axisFactor $ toRadius $ partialX f) $ (radius_eventually hf).mono fun _ ↦ partialX_toRadius), partialX_axisFactor $ toRadius_differentiableAt hx, partialX_toRadius hx, toRadius]
  ring
end
theorem axialOp2_toRadius {b f}
    (hf : ContDiffAt ℝ 2 f $ radiusPoint w) (hL : L h w.2 ≠ 0) :
    axialOp2 h b (toRadius f) w = Z2 h b f (radiusPoint w) :=
  (axialOp_congr_germ h $ (radius_eventually hf).mono fun _ ↦ axialOp_toRadius h b).trans $ axialOp_toRadius h _ (Z_smoothAt hf hL).differentiableAt_one
abbrev TailIndex := Option $ ℕ × ℕ
def transportIndices :=
  ((pairs N).filter fun ij ↦ N < ij.1 + ij.2).insertNone
def transportPower (e : ℝ) : TailIndex → ℝ
  | none => e - 1 + slowOrder h (N + 1)
  | some ij => e - 1 + slowOrder h (ij.1 + ij.2)
def transportTerm (e α : ℝ)
    (v u f : ℕ → InnerProfile) : TailIndex → InnerProfile
  | none => fun w ↦ -Z2 h (e + slowOrder h N) (f N) w
  | some ij => fun w ↦ transportKernel h e α v u f w ij.1 ij.2
attribute [local simp] transportIndices transportPower transportTerm transportTail transportKernel pairTail
theorem mem_transportIndices_some {ij} :
    some ij ∈ transportIndices N → N < ij.1 + ij.2 := by
  simp
theorem transportTail_eq_finite_monomials q h e α
    v u f w :
    transportTail N q h e α v u f w =
      ∑ i ∈ transportIndices N, q ^ transportPower N h e i * transportTerm N h e α v u f i w := by
  simp
  ring
theorem transportPower_lower {h} (hh : 0 < h) N e
    {i} (hi : i ∈ transportIndices N) :
    e - 1 + slowOrder h (N + 1) ≤ transportPower N h e i := by
  cases i
  aesop
  simp [slowOrder_mono hh $ mem_transportIndices_some N hi]
abbrev PressureIndex := Sum TailIndex TailIndex
def pressureIndices :=
  (transportIndices N).disjSum $ transportIndices N
def pressurePower : PressureIndex → ℝ
  | inl i => transportPower N h 0 i
  | inr none => pressureExponent h + slowOrder h (N + 1)
  | inr $ some ij => pressureExponent h + slowOrder h (ij.1 + ij.2)
def pressureTerm (f : SlowProfiles) : PressureIndex → InnerProfile
  | inl i => transportTerm N h 0 (-(1 / 2)) f.flux f.axial f.flux i
  | inr none => omegaCoefficient h f N
  | inr $ some ij => fun w ↦ -(2 * w.1 * C⁻¹ ^ 2) * (phi f ij.1 w * phi f ij.2 w)
theorem pressureTail_eq_finite_monomials q :
    pressureTail N q h C f w =
      ∑ i ∈ pressureIndices N, q ^ pressurePower N h i * pressureTerm N h C f i w := by
  unfold pressureIndices pressurePower pressureTerm pressureTail
  simp [mul_sum]
  ring
variable {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
include hh hh1
theorem radialTail_eq_finite_monomials N C f (hp : p.1 < 1) :
    ∑ i ∈ pressureIndices N,
        q h p ^ (pressurePower N h i - 1) *
          (pressureTerm N h C f i (inner h p) /
            (2 * (inner h p).1)) = pressureTail N (q h p) h C f (inner h p) / (2 * p.2.1) := by
  rw [pressureTail_eq_finite_monomials, sum_div, ← q_mul_X hh hh1 hp]
  simp [rpow_sub $ q_pos hh hh1 hp]
  field_simp
theorem normalized_axial_viscosity {F} (hF : Smooth uIoo1 F) (hFE : ∀ R, 0 < R → ∀ eta ∈ uIoo1, F (R, eta) = E (R ^ 2 / 2, eta)) {R} (heta : eta ∈ uIoo1) (hR : 0 < R) :
    deriv (deriv $ RenormalizedHeatMoment.uTheta h E (eta ^ 2) R) eta =
      axialOp2 h (-A h) F (R, eta) := by
  let p := (eta ^ 2, R ^ 2 / 2, eta)
  obtain ⟨ht, hqp, hep⟩ : _ ∧ q h p = 1 ∧ SimilarityProfile.eta h p = eta := RenormalizedHeatMoment.normalized_coordinates hh hh1 heta
  have hip : inner h p = radiusPoint (R, eta) := by
    unfold SimilarityProfile.inner X radiusPoint
    grind
  have hN := isOpen_Ioo.mem_nhds heta
  have hE : ContDiffAt ℝ 2 E (R ^ 2 / 2, eta) := ((fromRadius_smoothAt (by positivity) $ pointSmooth isOpen_Ioo hF heta).congr_of_eventuallyEq $ by
    filter_upwards [prod_mem_nhds (Ioi_mem_nhds $ show 0 < _ by positivity) hN] with y hy
    simpa [fromRadius, mul_pow, le_of_lt hy.1.out] using (hFE (sqrt $ 2 * y.1) (by simp_all) _ hy.2).symm).of_le $ nat_le_infty 2
  have hL := (L_pos hh.le hh1 ht.le).ne'
  rw [axialOp2, axialOp_congr_germ h $ (eventuallyEq_nhds (g := toRadius E) $ by
      filter_upwards [prod_mem_nhds (Ioi_mem_nhds hR) hN] with y hy
      aesop).mono fun _ ↦ axialOp_congr_germ h, ← axialOp2,
    axialOp2_toRadius h hE hL,
    funext $ RenormalizedHeatMoment.uTheta_eq_similarity_pullback _ _ _ _, deriv_eq (((continuousAt_const.prodMk $ continuousAt_const.prodMk continuousAt_id).eventually $ eventually_C2_inner hh hh1 ht $ hip ▸ hE).mono fun z hz ↦ (hasDerivAt_pullback_z hh hh1 (p := (p.1, _, z)) ht $ hz.differentiableAt two_ne_zero).deriv), (hasDerivAt_pullback_z hh hh1 ht $ (Z_smoothAt (hip ▸ hE) $ hip ▸ hL).differentiableAt_one).deriv]
  unfold pullback
  simp_all
  rfl
end SlowResidualMatching
-- === NavierStokes.GlobalSlowProfiles ===
namespace GlobalSlowProfiles
open AxisSourceRegularity PositiveAxisExistence PositiveOrderMoments ProfileHistories SimilarityProfile SlowRecursion SlowStressSupport TransportPrimitive EvenRadialDescent SlowResidualMatching Finset
open SlowExpansionResidual hiding slowOrder
variable {h eta R B inner rho : ℝ} {U : Set ℂ} {stop : ℝ} {base : Fin 5 → InnerProfile} (S : Set ℝ) (c : ℝ)
abbrev Field := R2 → ℝ
abbrev region := (univ : Set ℝ) ×ˢ S
abbrev Smooth (f : Field) := SmOn f $ region S
structure Regular f : Prop where
  smooth : Smooth S f
  even : ∀ eta ∈ S, ∀ R, f (-R, eta) = f (R, eta)
open Regular
theorem const : Regular S fun _ ↦ c :=
  ⟨contDiffOn_const, by simp⟩
section
variable {S f g} (hf : Regular S f) (hg : Regular S g)
include hf hg
theorem Regular.add :
    Regular S $ f + g := ⟨hf.smooth.add hg.smooth, by simp +contextual [even hf, even hg]⟩
theorem Regular.mul :
    Regular S $ f * g := ⟨hf.smooth.mul hg.smooth, by simp +contextual [even hf, even hg]⟩
end
def regularAlgebra : Subalgebra ℝ Field where
  carrier := {f | Regular S f}
  add_mem' := add
  mul_mem' := mul
  algebraMap_mem' := const S
abbrev EvenProfile := ↥(regularAlgebra S)
section
variable {S} (f g : EvenProfile S) (w)
instance : CoeFun (EvenProfile S) (fun _ ↦ Field) := ⟨fun f ↦ f.1⟩
theorem EvenProfile.smooth : Smooth S f := f.2.smooth
@[simp] theorem one_apply : (1 : EvenProfile S) w = 1 := rfl
@[simp] theorem zero_apply : (0 : EvenProfile S) w = 0 := rfl
@[simp] theorem neg_apply :
    (-f) w = -f w := rfl
@[simp] theorem sub_apply :
    (f - g) w = f w - g w := rfl
@[simp] theorem mul_apply :
    (f * g) w = f w * g w := rfl
@[simp] theorem add_apply :
    (f + g) w = f w + g w := rfl
end
@[simp] theorem sum_apply {ι} {S} s
    (f : ι → EvenProfile S) w : (∑ i ∈ s, f i) w = ∑ i ∈ s, f i w := by simp_all
def constant :=
  algebraMap ℝ (EvenProfile S) c
@[simp] theorem constant_apply w : constant S c w = c := rfl
def radiusSquared : EvenProfile S :=
  ⟨fun w ↦ w.1 ^ 2 / 2, by
    unfold Smooth SmOn
    fun_prop, by simp⟩
def parameter : EvenProfile S :=
  ⟨Prod.snd, contDiffOn_snd, by simp⟩
structure Domain h : Prop where
  isOpen : IsOpen S
  denominator : ∀ eta ∈ S, ell h eta ≠ 0
local instance instGSPOpen : CoeOut (Domain S h) (IsOpen S) := ⟨Domain.isOpen⟩
section
variable {S} (hS : IsOpen S) (f : EvenProfile S)
def inverse (hf : ∀ w ∈ region S, f w ≠ 0) : EvenProfile S :=
  ⟨fun w ↦ (f w)⁻¹, f.smooth.inv hf, by simp +contextual [even f.2]⟩
def coreCutoff inner stop (w : R2) :=
  1 - cutoff inner stop (w.1 ^ 2 / 2)
section
include hS
def etaDerivative :
    EvenProfile S :=
  ⟨de f, smooth_de hS f.smooth, fun eta heta R ↦ (parameter_hasDerivAt hS f.smooth heta).unique $ (parameter_hasDerivAt hS f.smooth heta).congr_of_eventuallyEq $ eventually_of_mem (hS.mem_nhds heta) fun t ht ↦ even f.2 _ ht R⟩
def xDerivative :
    EvenProfile S :=
  ⟨fun w ↦ 2 * reduceFamily f w,
    contDiffOn_const.mul $ reduceFamily_contDiffOn isOpen_univ hS (by simp) f.smooth,
    fun _ heta _ ↦ congrArg _ $ reduceFamily_even_on isOpen_univ
      (by simp) (fun r _ ↦ even f.2 _ heta r) trivial⟩
theorem radius_mul_xDerivative (heta : eta ∈ S) :
    R * xDerivative hS f (R, eta) = dr f (R, eta) := by
  rw [← (radial_hasDerivAt hS f.smooth heta).deriv]
  simpa [EvenRadialDescent.radialPartial, xDerivative, mul_assoc, mul_left_comm] using reduceFamily_identity_on isOpen_univ trivial ordConnected_univ (slice_smooth f.smooth heta).contDiffOn (fun r _ ↦ even f.2 _ heta r) trivial
def massAverage :
    EvenProfile S :=
  ⟨fun w ↦ 2 * ∫ t in 0..1, t * f (t * w.1, w.2), contDiffOn_const.mul $ SmoothParameterIntegral.contDiffOn_intervalIntegral_of_smoothAt (isOpen_univ.prod hS) zero_le_one fun p hp t _ ↦ contDiffAt_snd.mul $ ContDiffAt.comp (p, t) (pointSmooth hS f.smooth hp.2) $ by fun_prop, by simp +contextual [even f.2]⟩
def pressureFromSource source := radiusSquared S * massAverage hS source
theorem massHistory_eq_massAverage :
    massHistory f = pressureFromSource hS f := by
  ext w
  unfold massHistory pressureFromSource massAverage radiusSquared weightedAxial
  simp [primitive_eq_mul_average, ProfileHistories.average, mul_right_comm _ w.1]
  ring
end
variable (d : Domain S h) (C : ℝ) (phi : EvenProfile S)
def inverseDenominator :=
  inverse (1 - constant S (2 * h) * parameter S ^ 2)
    fun w hw ↦ d.denominator _ hw.2
@[simp] theorem inverseDenominator_apply
    w : inverseDenominator d w = (ell h w.2)⁻¹ := rfl
def betaFromU lam u :=
  (constant S 2 * parameter S * u -
    constant S (2 * (dScale h + lam)) * parameter S * massAverage d u -
    (1 - parameter S ^ 2) * massAverage d (etaDerivative d u)) *
      inverseDenominator d
theorem betaFromU_eq_fluxHistory lam u w (hw : w.2 ∈ S) :
    w.1 ^ 2 / 2 * betaFromU d lam u w = fluxHistory h lam u w := by
  unfold fluxHistory betaFromU parameter edge
  simp [massHistory_eq_massAverage d.isOpen, show parameterMassHistory u w = massHistory (etaDerivative d u) w from integral_congr fun t _ ↦ weightedAxial_parameterPartial_on d u.smooth hw, pressureFromSource, radiusSquared]
  ring
def timeOp b f :=
  (-constant S b * f + constant S (D h) * parameter S *
    etaDerivative d f + radiusSquared S * xDerivative d f) * inverseDenominator d
def axialOp b f :=
  (constant S (2 * b) * parameter S * f + (1 - parameter S ^ 2) * etaDerivative d f -
    constant S 2 * parameter S * radiusSquared S * xDerivative d f) * inverseDenominator d
def axialOp2 b f :=
  axialOp d (b - D h) $ axialOp d b f
section
variable (u beta : ℕ → EvenProfile S)
def shiftedAxial := previous fun k ↦ axialOp2 d (slowOrder h k - 1) $ beta k
def omegaDivX k :=
  radialSourceWith h k (radiusSquared S) (constant S 2) (constant S 4)
    (constant S (1 / 2) * ·) id (xDerivative d)
    (timeOp d) (axialOp d) (shiftedAxial d beta) u beta
def previousOmegaDivX := previous $ omegaDivX d u beta
end
def angularField w :=
  w.1 / C * phi w
theorem angularField_smooth :
    Smooth S $ angularField C phi := ContDiffOn.mul (by fun_prop) phi.smooth
variable (phi : ℕ → EvenProfile S)
section
variable (omega) (n : ℕ)
def pressureSource :=
  constant S (C ^ 2)⁻¹ * (∑ i ∈ range $ n + 1, phi i * phi (n - i)) -
    constant S (1 / 2) * omega
theorem actual_pressureGradient :
    jointPressureGradient n (angularField C $ phi ·)
      (fun p ↦ p.1 ^ 2 / 2 * omega p) = fun w ↦ w.1 * pressureSource C phi omega n w := by
  ext w
  unfold jointPressureGradient pressureGradient PositiveOrderMoments.cauchy PositiveAxisSystem.convolution slice angularField pressureSource
  by_cases h : w.1 = 0
  all_goals simp [mul_sum, h]
  field_simp
  simp [mul_sub, mul_sum, sum_mul]
  grind
theorem pressureFromSource_eq_pressureHistory :
    pressureFromSource hS (pressureSource C phi omega n) =
      pressureHistory n (angularField C $ phi ·)
        fun p ↦ p.1 ^ 2 / 2 * omega p := by
  rw [← massHistory_eq_massAverage, pressureHistory, actual_pressureGradient]
  rfl
end
def radialLift (f : AxisFunction rho U)
    (w : R2) := (f (w.1 / sqrt 2, ↑w.2)).re
def xProfile :=
  AlgHom.pi fun w : R2 ↦
    (Pi.evalAlgHom ℝ (fun _ : R2 ↦ ℝ) (sqrt $ 2 * w.1, w.2)).comp
      (regularAlgebra S).val
variable {w : R2} (hrho : 0 < rho) (hU : IsOpen U) (hSU : ∀ eta ∈ S, ↑eta ∈ U) (his : inner < stop) (hsrho : stop < rho ^ 2) (omega : EvenProfile S)
def cutoffLift
    {inner stop} (his : inner < stop) (hsrho : stop < rho ^ 2)
    (f : AxisFunction rho U) : EvenProfile S := by
  have radialLift_mem {R} (hR : R ^ 2 / 2 < rho ^ 2) : R / sqrt 2 ∈ Ioo _ rho :=
    abs_lt.mp $ abs_lt_of_sq_lt_sq (by simpa [div_pow]) hrho.le
  refine ⟨fun w ↦ coreCutoff inner stop w * radialLift f w, ?_, ?_⟩
  all_goals unfold coreCutoff radialLift
  intro w hw
  apply ContDiffAt.contDiffWithinAt
  by_cases hR : w.1 ^ 2 / 2 < rho ^ 2
  have := f.smooth.contDiffAt $ prod_mem_nhds (isOpen_Ioo.mem_nhds $ radialLift_mem hR) $ hU.mem_nhds $ hSU _ hw.2
  have := cutoff_contDiff inner stop
  have : Sm re := reCLM.contDiff
  have : Sm ofReal := ofRealCLM.contDiff
  unfold Raw at *
  fun_prop
  apply contDiffAt_const.congr_of_eventuallyEq
  filter_upwards [continuousAt_const.eventually_lt ((continuousAt_fst.pow 2).div_const 2) $ lt_of_lt_of_le hsrho $ le_of_not_gt hR] with p hp
  erw [cutoff_one his hp.le, sub_self, zero_mul]
  intro eta heta R
  by_cases hR : stop ≤ R ^ 2 / 2
  simp [cutoff_one his, hR]
  simp [neg_div, f.even (radialLift_mem $ lt_trans (lt_of_not_ge hR) hsrho) $ hSU eta heta]
theorem cutoffLift_zero f {w} (hw : stop ≤ w.1 ^ 2 / 2) :
    cutoffLift hrho hU hSU his hsrho f w = 0 := by
  unfold cutoffLift coreCutoff
  simp [cutoff_one his hw]
theorem cutoffLift_xProfile {f} (hX : 0 ≤ w.1) (hi : w.1 ≤ inner) :
    xProfile (cutoffLift hrho hU hSU his hsrho f) w = profile f w := by
  unfold xProfile cutoffLift coreCutoff radialLift profile
  simp [mul_pow, hX, cutoff_zero his hi]
def evenCorrection {f} (hf : Smooth S f) : EvenProfile S :=
  ⟨fun w ↦ f w + f (-w.1, w.2), hf.add $ hf.comp
    (by fun_prop) fun w hw ↦ ⟨trivial, hw.2⟩,
    fun _ _ _ ↦ by ring⟩
abbrev Exterior := exterior
theorem exterior_previousOmegaDivX {u beta} n (hB : 0 < B)
    (hb : ∀ j < n, Exterior B S $ beta j) : Exterior B S $ previousOmegaDivX d u beta n := by
  intro eta heta R hR
  unfold previousOmegaDivX omegaDivX shiftedAxial axialOp2
  rcases n with _ | _ | k
  all_goals simp (maxDischargeDepth := 6) [Nat.sum_antidiagonal_eq_sum_range_succ_mk, fun f (hf : Exterior B S f) ↦ hf eta heta R hR, show ∀ f : EvenProfile S, Exterior B S f → Exterior B S (xDerivative d f) ∧ ∀ b, Exterior B S (timeOp d b f) ∧ Exterior B S (axialOp d b f) from fun f hf ↦ by
    refine (fun hx ↦ ⟨hx, ?_⟩) fun eta heta R hR ↦
      eq_zero_of_ne_zero_of_mul_left_eq_zero (by grind) $ (radius_mul_xDerivative d f heta).trans $ exterior_dr d f.smooth hf eta heta R hR
    have := exterior_de d f.smooth hf
    simp_all +contextual [exterior, etaDerivative, timeOp, axialOp], hb]
theorem moments_congr_prefix {omega} (hu : ∀ R > 0, ∀ j ≤ n, u j R = u' j R ∧ e j R = e' j R) :
    moments n u e omega = moments n u' e' omega :=
  funext fun i ↦ setIntegral_congr_fun measurableSet_Ioi fun R hR ↦ by
    unfold rowDensity pressureGradient PositiveOrderMoments.cauchy PositiveAxisSystem.convolution
    simp [sum_range, hu R hR, Fin.is_le]
theorem actual_pressureGradient_smooth n :
    Smooth S $ jointPressureGradient n (angularField C $ phi ·)
      fun p ↦ p.1 ^ 2 / 2 * omega p :=
  actual_pressureGradient .. ▸ contDiffOn_fst.mul $ EvenProfile.smooth _
def AgreeOutsidePatch a b (f g : Field) :=
  EqOn f g {w | abs w.1 ≤ a ∨ b ≤ w.1}
theorem reconstructed_beta_exterior lam (u : EvenProfile S) (hB : 0 < B) (hu : Exterior B S u) (hm : ∀ eta ∈ S, positiveIntegral (fun R ↦ R * u (R, eta)) = 0) :
    Exterior B S $ betaFromU d lam u := by
  have hmass : Exterior B S $ massHistory u := fun z hz R hR ↦ (positiveIntegral_eq_primitive hB hR fun t ht ↦ by simp [weightedAxial, hu z hz t ht]).symm.trans $ hm z hz
  intro eta heta R hR
  refine eq_zero_of_ne_zero_of_mul_left_eq_zero (ne_of_gt $ by nlinarith) $ (betaFromU_eq_fluxHistory d lam u _ heta).trans ?_
  simp [fluxHistory, hu eta heta R hR, hmass eta heta R hR, (massHistory_parameterPartial_on d u.smooth heta).symm.trans $ exterior_de d (smooth_pr d $ contDiffOn_fst.mul u.smooth) hmass eta heta R hR]
end
structure Coefficient where
  (phi axial beta pressure : EvenProfile S)
structure Scheme (h C : ℝ) where
  domain : Domain S h
  nonzero_scale : C ≠ 0
  lam : ℝ
  lam_pos : 0 < lam
  (a b B : ℝ)
  a_pos : 0 < a
  a_lt_b : a < b
  b_le_B : b ≤ B
  base : Coefficient S
  base_axial_exterior : Exterior B S base.axial
  base_beta_exterior : Exterior B S base.beta
  amplitude : Rfn
  amplitude_smooth : SmOn amplitude S
  amplitude_ne : ∀ eta ∈ S, amplitude eta ≠ 0
  base_axial_patch : ∀ eta ∈ S, ∀ R ∈ Ioo a b, base.axial (R, eta) = 0
  base_angular_patch : ∀ eta ∈ S, ∀ R ∈ Ioo a b,
    angularField C base.phi (R, eta) = background lam (amplitude eta) R
  (seedAxial seedPhi : ℕ → EvenProfile S)
  seedAxial_exterior : ∀ n, Exterior B S $ seedAxial n
  seedPhi_exterior : ∀ n, Exterior B S $ seedPhi n
open Scheme LocalHierarchy Coefficient
section
variable {S}
section
variable {h C : ℝ} (s : Scheme S h C)
theorem Scheme.B_pos : 0 < s.B :=
  by linarith [a_pos s, a_lt_b s, b_le_B s]
structure Admissible n where
  data : Coefficient S
  axial_exterior : Exterior s.B S data.axial
  beta_exterior : Exterior s.B S data.beta
  phi_exterior : 0 < n → Exterior s.B S data.phi
  pressure_exterior : 0 < n → Exterior s.B S data.pressure
  zero_data : n = 0 → data = s.base
  axial_agreement : 0 < n → AgreeOutsidePatch s.a s.b data.axial (seedAxial s n)
  phi_agreement : 0 < n → AgreeOutsidePatch s.a s.b data.phi (seedPhi s n)
variable (n : ℕ) (previous : ∀ j < n, Admissible s j)
def previousPhi j :=
  if hj : j < n then phi (previous j hj).data else seedPhi s n
variable {s n}
def previousAxial j :=
  if hj : j < n then axial (previous j hj).data else seedAxial s n
def previousBeta j :=
  if hj : j < n then beta (previous j hj).data else 0
variable (s n)
def previousSource :=
  previousOmegaDivX s.domain (previousAxial previous) (previousBeta previous) n
variable {s n}
def StepProperties (out : Admissible s n) :=
  beta out.data = betaFromU s.domain (slowOrder h n) out.data.axial ∧
  pressure out.data = pressureFromSource s.domain
    (pressureSource C (update (previousPhi s n previous) n out.data.phi)
      (previousSource s n previous) n) ∧
  ∀ eta ∈ S, moments n
    (slice (update (previousAxial previous) n out.data.axial ·) eta)
    (slice (angularField C $ update (previousPhi s n previous) n out.data.phi ·) eta)
    (fun R ↦ R ^ 2 / 2 * previousSource s n previous (R, eta)) = 0
end
open Admissible
attribute [local simp] slice previousAxial previousPhi evenCorrection in
theorem exists_step {C} {s : Scheme S h C} {n} (hn : 0 < n) (previous : ∀ j < n, Admissible s j) :
    ∃ out, StepProperties previous out := by
  let u := previousAxial previous
  let p := previousPhi s n previous
  let o := previousSource s n previous
  have ha := a_pos s
  have := nonzero_scale s
  have hA' := amplitude_ne s
  have h0 := zero_data (previous 0 hn) rfl
  choose hpx hux using fun j ↦ show (0 < j → Exterior s.B S (p j)) ∧ Exterior s.B S (u j) by
    unfold p u previousPhi previousAxial
    split_ifs
    use phi_exterior _, axial_exterior _
    simp [seedPhi_exterior, seedAxial_exterior]
  have ho : Exterior s.B S o := exterior_previousOmegaDivX _ n s.B_pos fun j hj ↦ by simp [previousBeta, hj, beta_exterior]
  let eraw := (angularField C $ p ·)
  let oraw q := q.1 ^ 2 / 2 * o q
  have hs eta heta R hR := jointRowDensity_exterior hn _ eraw oraw _ (fun j _ ↦ hux j eta heta R hR) (fun j hj _ ↦ mul_eq_zero_of_right _ $ hpx j hj eta heta R hR) $ mul_eq_zero_of_right _ $ ho eta heta R hR
  have hd i : Smooth S (jointRowDensity n (u ·) eraw oraw · i) := by
    have hu j (_ : j ≤ n) := (u j).smooth
    fin_cases i
    exact contDiffOn_fst.mul $ hu n le_rfl
    exact smooth_weighted (angularField_smooth _ _) 2
    exact actual_pressureGradient_smooth C p o n
    exact smooth_weighted (smooth_conv hu fun j _ ↦ angularField_smooth _ _) 2
    exact (contDiffOn_fst.mul $ smooth_conv hu hu).sub $ ContDiffOn.mul (by fun_prop) $ actual_pressureGradient_smooth C p o n
  let M a b eta := moments n (slice a eta) (slice b eta) fun R ↦ oraw (R, eta)
  let debt eta := -M (u ·) eraw eta
  have hdebt i := (((smooth_pr s.domain $ hd i).comp (contDiffOn_const.prodMk contDiffOn_id) fun _ ↦ mk_mem_prod trivial).congr fun eta heta ↦ positiveIntegral_eq_primitive s.B_pos le_rfl fun R hR ↦ congrFun (hs eta heta R hR) i).neg
  have hdu : Smooth S fun w ↦ repairU s.lam (amplitude s w.2) s.a s.b (debt w.2) w.1 := repair_joint_contDiffOn (d := (axialDebt _ $ debt ·)) $ contDiffOn_pi.2 fun i ↦ by
    fin_cases i
    exact hdebt 0
    exact (hdebt 3).div s.amplitude_smooth hA'
  have hde : Smooth S fun w ↦ C * repairE s.lam (amplitude s w.2) s.a s.b (debt w.2) w.1 := contDiffOn_const.mul $ repair_joint_contDiffOn (d := (angularDebt _ $ debt ·)) $ contDiffOn_pi.2 fun i ↦ by
    fin_cases i
    exact hdebt 1
    exact ((hdebt 2).div_const 2).div s.amplitude_smooth hA'
    exact (hdebt 4).neg.div s.amplitude_smooth hA'

  let un := u n + evenCorrection hdu
  let pn := p n + evenCorrection hde
  choose hua hpa using show AgreeOutsidePatch s.a s.b un (seedAxial s n) ∧ AgreeOutsidePatch s.a s.b pn (seedPhi s n) by
    constructor
    all_goals
      rintro ⟨R, eta⟩ hR
      clear hs
      simp +zetaDelta [repair_zero (R := R) s.a_lt_b $ by grind [abs_le], repair_zero (R := -R) s.a_lt_b $ by grind [abs_le]]
  have hue eta he R hR := (hua $ .inr $ le_trans s.b_le_B hR).trans $ seedAxial_exterior s n eta he R hR
  have hpe eta he R hR := (hpa $ .inr $ le_trans s.b_le_B hR).trans $ seedPhi_exterior s n eta he R hR
  have hm eta (heta : eta ∈ S) : M (update u n un ·) (angularField C $ update p n pn ·) eta = 0 := by
    refine (moments_congr_prefix fun R hR j _ ↦ ⟨?_, ?_⟩).trans $ (moments_repair hn s.a_lt_b _ (slice _ eta) (slice eraw eta) _ s.lam_pos (hA' eta heta) ha (by simpa [u, hn, h0] using base_axial_patch s eta heta) (by simpa +zetaDelta [hn, h0] using base_angular_patch s eta heta) fun i ↦ ((slice_smooth (hd i) heta).continuous.integrableOn_Icc (a := 0) (b := s.B)).of_forall_sdiff_eq_zero measurableSet_Ioi fun R hR ↦ congrFun (hs eta heta R $ by grind) i).trans $ add_neg_cancel _
    all_goals
      by_cases j = n
      all_goals simp +zetaDelta [angularField, repair_zero (R := -R) s.a_lt_b $ notMem_Ioo_of_le $ by linarith, *]
      try field_simp
  exact ⟨⟨⟨pn, un, _, pressureFromSource _ $ pressureSource C (update p n pn) o n⟩, hue,
    reconstructed_beta_exterior _ _ un s.B_pos hue fun eta heta ↦ by simpa [M, moments, rowDensity] using congrFun (hm eta heta) 0,
    fun _ ↦ hpe,
    fun _ eta heta R hR ↦ by
      rw [pressureFromSource_eq_pressureHistory, pressureHistory, primitive, ← positiveIntegral_eq_primitive s.B_pos hR fun r hr ↦ by
        simp [actual_pressureGradient, pressureSource, ho eta heta r hr]
        refine .inr $ .inr $ sum_eq_zero fun i hi ↦ ?_
        cases i
        all_goals simp [update_apply, apply_ite, ite_apply, hpe eta heta r hr, hpx _ _ eta heta r hr]]
      exact congrFun (hm eta heta) 2,
    by omega, fun _ ↦ hua, fun _ ↦ hpa⟩, rfl, rfl, hm⟩
section
variable {h C : ℝ} (s : Scheme S h C)
def step {n} (hn : 0 < n)
    (previous : ∀ j < n, Admissible s j) :=
  Classical.choose $ exists_step hn previous
def recursionStep :
    ∀ n, (∀ j < n, Admissible s j) → Admissible s n
  | 0, _ => ⟨s.base, base_axial_exterior s, base_beta_exterior s, nofun, nofun, fun _ ↦ rfl, nofun, nofun⟩
  | n + 1, previous => step s n.succ_pos previous
def sequence n := Nat.lt_wfRel.wf.fix (recursionStep s) n
def profiles n :=
  data $ sequence s n
end
variable {C : ℝ} (s : Scheme S h C)

theorem profiles_zero : profiles s 0 = s.base :=
  zero_data _ rfl
theorem profiles_axial_exterior n :
    Exterior s.B S (profiles s n).axial := axial_exterior _
theorem profiles_beta_exterior n :
    Exterior s.B S (profiles s n).beta := beta_exterior _
attribute [local simp] profiles previousAxial previousPhi update_apply
theorem previousSource_sequence :
    previousSource s n (fun j _ ↦ sequence s j) =
      previousOmegaDivX s.domain (axial $ profiles s ·) (beta $ profiles s ·) n := by
  unfold previousSource previousBeta previousOmegaDivX omegaDivX shiftedAxial
  rcases n with _ | _ | k
  all_goals simp [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, Fin.is_le]
variable {n : ℕ} (hn : 0 < n)
include hn
theorem sequence_step_spec :
    StepProperties (fun j _ ↦ sequence s j) $ sequence s n := by
  cases n
  omega
  rw [sequence, WellFounded.fix_eq]
  exact Classical.choose_spec $ exists_step hn _
theorem profiles_phi_exterior :
    Exterior s.B S (profiles s n).phi := phi_exterior _ hn
theorem profiles_pressure_exterior :
    Exterior s.B S (profiles s n).pressure := pressure_exterior _ hn

section
variable (hR : s.b ≤ R)
include hR
theorem profiles_outer_axial : axial (profiles s n) (R, eta) = seedAxial s n (R, eta) :=
  axial_agreement _ hn $ .inr hR
theorem profiles_outer_phi : phi (profiles s n) (R, eta) = seedPhi s n (R, eta) :=
  phi_agreement _ hn $ .inr hR
end
theorem profiles_moments (heta : eta ∈ S) :
    moments n
      (slice (axial $ profiles s ·) eta)
      (slice (angularField C $ phi $ profiles s ·) eta)
      (fun R ↦ R ^ 2 / 2 * previousOmegaDivX s.domain
        (axial $ profiles s ·) (beta $ profiles s ·) n (R, eta)) = 0 := by
  rw [← (sequence_step_spec s hn).2.2 eta heta, previousSource_sequence]
  apply moments_congr_prefix
  unfold slice
  simp
  grind
theorem profiles_beta_eq :
    beta (profiles s n) = betaFromU s.domain (slowOrder h n) (profiles s n).axial :=
  (sequence_step_spec s hn).1
variable {s} in
theorem profiles_pressure_eq :
    pressure (profiles s n) = pressureFromSource s.domain
      (pressureSource C (phi $ profiles s ·)
        (previousOmegaDivX s.domain (axial $ profiles s ·)
          (beta $ profiles s ·) n) n) := by
  rw [← previousSource_sequence]
  apply (sequence_step_spec s hn).2.1.trans
  unfold pressureSource
  rw [sum_congr rfl fun i hi ↦ ?_]
  simp at hi ⊢
  grind
end
variable {S}
theorem xProfile_radius (f : EvenProfile S) (hR : 0 ≤ R) eta :
    xProfile f (R ^ 2 / 2, eta) = f (R, eta) := by
  simp [xProfile, mul_div_cancel₀, sqrt_sq hR]
theorem xProfile_cont {u : EvenProfile S} (heta : eta ∈ S) : Continuous fun X ↦ xProfile u (X, eta) :=
  (slice_smooth u.smooth heta).continuous.comp $ by fun_prop
theorem xProfile_eq_of_Ioo {f g : EvenProfile S} {w}
    (heta : w.2 ∈ S) (hi : 0 < inner) (hX : 0 ≤ w.1) (hXi : w.1 ≤ inner)
    (he : ∀ X ∈ Ioo 0 inner, xProfile f (X, w.2) = xProfile g (X, w.2)) :
    xProfile f w = xProfile g w :=
  EqOn.closure he (xProfile_cont heta) (xProfile_cont heta) $ closure_Ioo hi.ne ▸ ⟨hX, hXi⟩
@[simp] theorem xProfile_constant w :
    xProfile (constant S c) w = c := rfl
section
variable (hS : IsOpen S) (f : EvenProfile S) (d : Domain S h) {w : R2} (hX : 0 < w.1) (heta : w.2 ∈ S)
include hX heta
include hS in
theorem xProfile_contDiffAt : SmAt (xProfile f) w :=
  fromRadius_smoothAt hX $ pointSmooth hS f.smooth heta
theorem xProfile_partialX :
    partialEta (xProfile f) w = xProfile (etaDerivative hS f) w ∧ partialX (xProfile f) w = xProfile (xDerivative hS f) w := by
  use (hasDerivAt_parameterProfile $ (xProfile_contDiffAt hS f hX heta).diffAt).unique $ parameter_hasDerivAt hS f.smooth (w := (sqrt $ 2 * _, _)) heta
  erw [partialX_fromRadius hX $ ContDiffAt.diffAt $ pointSmooth hS f.smooth heta, div_eq_iff $ by positivity]
  exact (radius_mul_xDerivative hS f heta).symm.trans $ mul_comm _ _
include d in
theorem previousOmega_ofBeta (hb : ∀ j, SmAt (bt j) w) :
    previous (omegaCoefficient h (ofBeta ph u bt pr) · w) n / w.1 = AxisSourceRegularity.previousOmegaDivX h u bt n w := by
  cases n
  aesop
  simp [omegaCoefficient_eq_omega, ofBeta, omega_axisFactor _ _ _ _ _ (fun j _ ↦ (hb j).of_le $ nat_le_infty 2) $ d.denominator _ heta, ne_of_gt hX]
  rfl
variable {f b}
attribute [local simp] parameter ell CoordinateAlgebra.L radiusSquared mul_pow timeOp T CoordinateAlgebra.timeCoeff previousOmegaDivX AxisSourceRegularity.previousOmegaDivX omegaDivX AxisSourceRegularity.omegaDivX
theorem xProfile_axialOp :
    xProfile (axialOp d b f) w = Z h b (xProfile f) w := by
  unfold axialOp Z CoordinateAlgebra.axialCoeff
  simp [xProfile_partialX d f hX heta]
  unfold xProfile CoordinateAlgebra.d
  simp [le_of_lt hX]
  ring
theorem xProfile_previousOmegaDivX phi pr :
    previous (omegaCoefficient h (ofBeta phi (xProfile $ u ·) (xProfile $ bt ·) pr) · w) n / w.1 = xProfile (previousOmegaDivX d u bt n) w := by
  rw [previousOmega_ofBeta d hX heta fun j ↦ xProfile_contDiffAt d _ hX heta]
  have hN := prod_mem_nhds (Ioi_mem_nhds hX) $ IsOpen.mem_nhds d heta
  rcases n with _ | _ | k
  all_goals simp [shiftedAxial, axialOp2, shiftedAxialFactor, AxisSourceRegularity.Z2, AxisSourceRegularity.Z_congr_germ h _ $ eventually_of_mem hN fun p hp ↦ xProfile_axialOp d hp.1 hp.2, xProfile_axialOp d hX heta, xProfile_partialX d _ hX heta, eq_of_nhds $ partialX_congr_germ $ eventually_of_mem hN fun p hp ↦ (xProfile_partialX d.isOpen _ hp.1 hp.2).2]
  all_goals simp [xProfile, le_of_lt hX]
  all_goals ring
end
section
variable {h C rho : ℝ} {U : Set ℂ} {base : Fin 5 → InnerProfile} (s : Scheme S h C) (A : LocalHierarchy rho U h C base) (inner : ℝ)
structure Localization : Prop where
  radius_pos : 0 < rho
  parameter_open : IsOpen U
  parameter_embedding : ∀ eta ∈ S, ↑eta ∈ U
  inner_pos : 0 < inner
  inner_radius : inner < rho ^ 2
  inner_patch : inner < s.a ^ 2 / 2
  axial_seed : ∀ n w, 0 ≤ w.1 → w.1 ≤ inner →
    xProfile (seedAxial s n) w = profile (coefficients A n 1) w
  phi_seed : ∀ n w, 0 ≤ w.1 → w.1 ≤ inner →
    xProfile (seedPhi s n) w = profile (coefficients A n 0) w
structure BaseAgreement : Prop where
  phi : ∀ w, 0 ≤ w.1 → w.1 < inner → w.2 ∈ S →
    xProfile s.base.phi w = profile (coefficients A 0 0) w
  axial : ∀ w, 0 ≤ w.1 → w.1 < inner → w.2 ∈ S →
    xProfile s.base.axial w = profile (coefficients A 0 1) w
  beta : ∀ w, 0 ≤ w.1 → w.1 < inner → w.2 ∈ S →
    xProfile s.base.beta w = profile (coefficients A 0 4) w
end
open GlobalSlowProfiles.Localization Admissible
theorem massHistory_of_composition {u g} (hR : 0 ≤ R) (hu : ∀ r ∈ Icc 0 R, u (r, eta) = g (r ^ 2 / 2, eta)) :
    massHistory u (R, eta) = primitive g (R ^ 2 / 2, eta) := by
  have hint := integral_comp_mul_deriv_of_deriv_nonneg (g := fun X ↦ g (X, eta)) (a := 0) (b := R) (by fun_prop) (fun r _ ↦ (hasDerivAt_pow 2 r).div_const 2) fun r hr ↦ by grind
  simp at hint
  unfold massHistory primitive weightedAxial
  simp [← hint]
  exact integral_congr fun r hr ↦ by grind [Set.uIcc_of_le]
section
variable {C : ℝ} (s : Scheme S h C) {n : ℕ} {w : R2}
def asSlowProfiles
 :=
  ofBeta (xProfile $ phi $ profiles s ·)
    (xProfile $ axial $ profiles s ·) (xProfile $ beta $ profiles s ·)
    fun j ↦ xProfile $ pressure $ profiles s j
theorem profiles_pressureCoefficient (hn : 0 < n) (hX : 0 < w.1) (heta : w.2 ∈ S) :
    pressureCoefficient h C (asSlowProfiles s) n w = 0 := by
  have hS := s.domain.isOpen
  unfold pressureCoefficient
  erw [div_mul_eq_div_div_swap, xProfile_previousOmegaDivX s.domain hX heta]
  unfold asSlowProfiles ofBeta
  simp [profiles_pressure_eq hn, show ∀ q, partialX (xProfile $ pressureFromSource hS q) w = xProfile q w by
    intro q
    erw [(xProfile_partialX hS _ hX heta).2]
    change xDerivative hS _ _ = q _
    apply mul_left_cancel₀ $ sqrt_ne_zero'.2 $ mul_pos two_pos hX
    rw [radius_mul_xDerivative hS _ heta, ← massHistory_eq_massAverage hS q]
    exact radialPartial_primitive (D := parameterDomain hS) (contDiffOn_fst.mul q.smooth) ⟨trivial, heta⟩, convolution_eq_positiveAxis, pressureSource, PositiveAxisSystem.convolution]
  ring
variable {s : Scheme S h C} {A : LocalHierarchy rho U h C base} (L : Localization s A inner)
include L
theorem profiles_x_inner_axial {n} (hn : 0 < n) {w} (hX : 0 ≤ w.1) (hi : w.1 < inner) :
    xProfile (profiles s n).axial w = profile (coefficients A n 1) w :=
  (axial_agreement _ hn $ .inl $ by grind [sqrt_le_left, inner_patch L, a_pos s, sqrt_nonneg]).trans $ axial_seed L n w hX hi.le

def localExtension n i :=
  cutoffLift L.radius_pos L.parameter_open L.parameter_embedding
    (inner := inner) (stop := (inner + rho ^ 2) / 2)
    (by linarith [inner_radius L]) (by linarith [inner_radius L]) $ coefficients A n i
theorem localExtension_xProfile {w}
    (hX : 0 ≤ w.1) (hi : w.1 < inner) :
    xProfile (localExtension L 0 4) w = profile (coefficients A 0 4) w :=
  cutoffLift_xProfile L.radius_pos L.parameter_open L.parameter_embedding _ _ hX hi.le
variable (B0 : BaseAgreement s A inner)
include B0
theorem profiles_x_germs n {w} (hX : 0 < w.1) (hi : w.1 < inner) (heta : w.2 ∈ S) :
    xProfile (profiles s n).phi =ᶠ[𝓝 w] profile (coefficients A n 0) ∧
    xProfile (profiles s n).axial =ᶠ[𝓝 w] profile (coefficients A n 1) ∧
    xProfile (profiles s n).beta =ᶠ[𝓝 w] profile (coefficients A n 4) := by
  have hS := s.domain.isOpen
  simp [EventuallyEq, ← eventually_and]
  filter_upwards [prod_mem_nhds (Ioo_mem_nhds hX hi) $ hS.mem_nhds heta] with ⟨X, t⟩ ⟨⟨hX, hi⟩, h3⟩
  rcases n.eq_zero_or_pos with rfl | hn
  cases B0
  simp_all [profiles_zero, le_of_lt hX]
  use (phi_agreement _ hn $ .inl $ by grind [sqrt_le_left, inner_patch L, a_pos s, sqrt_nonneg]).trans $ phi_seed L n _ hX.le hi.le, profiles_x_inner_axial L hn hX.le hi
  obtain ⟨R, hR, rfl⟩ : ∃ R, 0 < R ∧ X = R ^ 2 / 2 := ⟨sqrt $ 2 * X, by positivity, by grind⟩
  rw [xProfile_radius _ hR.le]
  have hxr := lt_trans hi L.inner_radius
  let u := axial $ profiles s n
  have hm t ht := (massHistory_of_composition hR.le fun r hr ↦ (xProfile_radius u hr.1 t).symm).trans $ (integral_congr fun x hx ↦ by grind [Set.mem_uIcc, profiles_x_inner_axial L hn]).trans $ (primitive_eq_mul_average _ _).trans $ congrArg _ $ A.average n hn _ ⟨le_of_lt hX, hxr⟩ t $ parameter_embedding L t ht
  have hd F := hasDerivAt_parameterProfile $ (profile_contDiffAt L.radius_pos L.parameter_open F ⟨hX, hxr⟩ $ parameter_embedding L _ h3).diffAt
  apply mul_left_cancel₀ hX.ne'
  rw [profiles_beta_eq s hn, betaFromU_eq_fluxHistory _ _ _ (R, t) h3, fluxHistory, (xProfile_radius _ hR.le t).symm.trans $ profiles_x_inner_axial L hn hX.le hi, hm _ h3,
    ((massHistory_parameterPartial_on hS u.smooth (w := (R, t)) h3).symm.trans $ HasDerivAt.unique (parameter_hasDerivAt hS (smooth_pr hS $ contDiffOn_fst.mul u.smooth) h3) $ (((hd _).add $ hd _).const_mul $ R ^ 2 / 2).congr_of_eventuallyEq $ eventually_of_mem (hS.mem_nhds h3) hm), A.beta n hn _ ⟨hX, hxr⟩ t $ parameter_embedding L t h3]
  unfold newBeta betaValue actualJet slowOrder slowPower PositiveAxisSystem.a dScale
  simp
  ring

attribute [local simp] hierarchyProfiles ofBeta actualJet in
theorem profiles_inner_tangential {n} (hn : 0 < n) {w} (hX : 0 < w.1) (hi : w.1 < inner) (heta : w.2 ∈ S) :
    angularCoefficient h (asSlowProfiles s) n w = 0 ∧
      axialCoefficient h (asSlowProfiles s) n w = 0 := by
  choose h0 h1 h4 using fun j (_ : j ≤ n) ↦ profiles_x_germs L B0 j hX hi heta
  have hv j hj : (asSlowProfiles s).flux j =ᶠ[𝓝 w] (hierarchyProfiles A).flux j := (h4 j hj).mul_left
  rw [angularCoefficient_congr_germ h n hv h1 h0,
    axialCoefficient_congr_germ h n hv h1 $ by
        filter_upwards [prod_mem_nhds (Ioo_mem_nhds hX hi) $ IsOpen.mem_nhds s.domain heta] with ⟨y, t⟩ ⟨⟨hX, hi⟩, heta⟩
        have hP := parameter_embedding L t heta
        change pressure (profiles s n) _ = _
        rw [profiles_pressure_eq hn, ← massHistory_eq_massAverage, massHistory_of_composition (sqrt_nonneg _) fun r hr ↦ (xProfile_radius _ hr.1 _).symm, sq_sqrt $ by positivity, mul_div_cancel_left₀ _ two_ne_zero, primitive, integral_eq_sub_of_hasDerivAt_of_le (f := fun X ↦ profile (coefficients A n 3) (X, t)) hX.le ((profile_smooth L.radius_pos L.parameter_open).continuousOn.comp (by fun_prop) fun X hX ↦ ⟨⟨hX.1, lt_of_le_of_lt hX.2 $ lt_trans hi L.inner_radius⟩, hP⟩) (fun x ⟨hx1, hx2⟩ ↦ ?_) $ (xProfile_cont heta).intervalIntegrable _ _]
        simp [profile, zero_axis A n hn 3 _ hP]
        have hr := lt_trans (lt_trans hx2 hi) L.inner_radius
        choose g0 g1 g4 using fun j ↦ profiles_x_germs L B0 j (w := (x, t)) hx1 (lt_trans hx2 hi) heta
        have hc F := profile_contDiffAt L.radius_pos L.parameter_open F ⟨hx1, hr⟩ hP
        apply (LeadingStress.partialX_hasDerivAt $ (hc _).diffAt).congr_deriv
        simpa [pressureSource, (eq_of_nhds $ g0 ·), (xProfile_previousOmegaDivX s.domain (w := (x, t)) hx1 heta 0 0).symm.trans $ (congrArg (previous · n / x) $ funext fun k ↦ omegaCoefficient_congr_germ (g := hierarchyProfiles A) h k (fun j _ ↦ (g4 j).mul_left) fun j _ ↦ g1 j).trans $ previousOmega_ofBeta s.domain (w := (x, t)) hx1 heta fun j ↦ hc _, PositiveAxisSystem.convolution, inverseSquare, div_eq_mul_inv, mul_comm] using (equations A n hn _ ⟨hx1, hr⟩ _ hP).2.1]
  have he := equations A n hn _ ⟨hX, lt_trans hi L.inner_radius⟩ _ $ parameter_embedding L _ heta
  unfold angularCoefficient axialCoefficient transportCoefficient recurrence transportLinear transportPair
  simp [convolution_eq_positiveAxis, sub_add_eq_add_sub]
  cases n
  omega
  constructor
  rw [sub_right_comm]
  convert sub_eq_zero_of_eq he.2.2.1.symm using 5
  all_goals try rfl
  funext i j
  congr 1
  unfold axisFactor
  simp
  field_simp
  rw [sub_right_comm, add_right_comm]
  convert sub_eq_zero_of_eq he.2.2.2.symm using 6
  all_goals try rfl
  funext i j
  congr 2
  apply mul_comm
end
def component (q : Coefficient S) (i : Fin 4) :=
  ![phi q, axial q, beta q, pressure q] i
end GlobalSlowProfiles
end NavierStokes
end
