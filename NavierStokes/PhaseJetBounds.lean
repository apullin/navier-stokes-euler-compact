import NavierStokes.OutgoingEntranceCone
import NavierStokes.PrimaryODE
import NavierStokes.RenormalizedHeatMoment
import PDE.Evolution.RadialPullback
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Phase-family jet bounds

Five-row and five-profile moment repairs and the jet bounds for the construction’s phase
families and moving frames (the general weighted jet calculus is in `PDE.JetAlgebra`).
-/

noncomputable section
namespace NavierStokes
open scoped BigOperators ContDiff Topology
open Filter Function MeasureTheory Set ContinuousLinearMap FlatCutoff LocalizedMomentRepair Real
section
variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open PhaseJetBounds
-- === NavierStokes.FiveRowRank ===
namespace FiveRowRank
open Fin
variable {n : ℕ}
abbrev Debt := R3
export TerminalCompensation (cellLower cellUpper
  cell_lower_lt_upper cell_separated cell_positive cell_union_subset)
variable (lam : ℝ)
def angularPowers : R3 := ![2, -2 - 2 * lam, -2 * lam]
def axialPowers : Fin 2 → ℝ := ![1, 1 - 2 * lam]
section
variable (hlam : 0 < lam)
include hlam
theorem angularPowers_injective : Injective $ angularPowers lam := by
  unfold Injective angularPowers
  simp [forall_fin_succ]
  grind
theorem axialPowers_injective : Injective $ axialPowers lam := by
  unfold Injective axialPowers
  simp
  grind
end
variable (C a b : ℝ) (d : Debt)
def angularDebt : R3 := ![0, -d 0 / (2 * C), d 2 / C]
def axialDebt : Fin 2 → ℝ := ![0, -d 1 / C]
def deltaV :=
  repair (angularPowers lam) (cellLower a b) (cellUpper a b)
    $ angularDebt C d
def gamma :=
  repair (axialPowers lam) (cellLower a b) (cellUpper a b)
    $ axialDebt C d
def background R := C * R ^ (-1 - 2 * lam)
section
variable (R : ℝ) (hR : 0 < R)
include hR
theorem pressure_weight :
    2 * background lam C R / R = 2 * C * R ^ (-2 - 2 * lam) := by
  simp [background, rpow_sub hR, rpow_neg hR.le]
  field_simp
theorem angular_weight :
    R ^ 2 * background lam C R = C * R ^ (1 - 2 * lam) := by
  simp [background, rpow_sub hR, rpow_neg hR.le]
  field_simp
end
def FiveRows (V G : Rfn) (d : Debt) (dv ga : Rfn) :=
  (∫ R, R ^ 2 * dv R) = 0 ∧
  (∫ R, R * ga R) = 0 ∧
  (∫ R, 2 * V R / R * dv R) = -d 0 ∧
  (∫ R, R ^ 2 * (G R * dv R + V R * ga R)) = -d 1 ∧
  (∫ R, 2 * R * G R * ga R - R * V R * dv R) = -d 2
theorem five_rows (hlam : 0 < lam) (hC : C ≠ 0) (ha : 0 < a) (hab : a < b) :
    FiveRows (background lam C) 0 d
      (deltaV lam C a b d) $ gamma lam C a b d := by
  have hm := repair_exact (d := angularDebt C d)
    (angularPowers_injective lam hlam) ?_ (cell_lower_lt_upper hab) $ cell_separated hab
  have hn := repair_exact (d := axialDebt C d)
    (axialPowers_injective lam hlam) ?_ (cell_lower_lt_upper hab) $ cell_separated hab
  have key {w φ : Rfn} {c p : ℝ} (hw : ∀ R > 0, w R = c * R ^ p) (hs : tsupport φ ⊆ Ioo a b) :
      ∫ R, w R * φ R = c * ∫ R, R ^ p * φ R := by
    rw [← integral_const_mul]
    congr 1 with R
    by_cases hR : φ R = 0
    simp [hR]
    grind [hs $ subset_tsupport _ hR]
  have hd : tsupport (deltaV lam C a b d) ⊆ Ioo a b :=
    (repair_tsupport_subset_open $ cell_lower_lt_upper hab).trans (cell_union_subset hab)
  rw [← deltaV] at hm
  rw [← gamma] at hn
  simp [forall_fin_succ, angularPowers, angularDebt, axialPowers, axialDebt] at hm hn
  simp [FiveRows, ← mul_assoc, integral_neg, key (pressure_weight lam C) hd, key (angular_weight lam C) $ (show tsupport (gamma lam C a b d) ⊆ Ioo a b from subset_trans (repair_tsupport_subset_open
    $ cell_lower_lt_upper hab) $ cell_union_subset hab), key (w := fun R ↦ R * background lam C R) (c := C) (p := -2 * lam) (fun R hR ↦ by
      rw [background, mul_left_comm, mul_comm R, ← rpow_add_one hR.ne']
      ring_nf) hd]
  grind
  all_goals intro
            positivity
def angularDebtLinearMap : Debt →ₗ[ℝ] R3 :=
  ⟨⟨angularDebt C, by simp [angularDebt, add_div, add_comm]⟩, by simp [angularDebt, mul_div_assoc, neg_div]⟩
def axialDebtLinearMap : Debt →ₗ[ℝ] Fin 2 → ℝ :=
  ⟨⟨axialDebt C, by simp [axialDebt, add_div, add_comm]⟩, by simp [axialDebt, mul_div_assoc, neg_div]⟩
def deltaVLinearMap :=
  (repairLinearMap (angularPowers lam) (cellLower a b) $ cellUpper a b).comp
    $ angularDebtLinearMap C
def gammaLinearMap :=
  (repairLinearMap (axialPowers lam) (cellLower a b) $ cellUpper a b).comp
    $ axialDebtLinearMap C
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem repair_joint_contDiffOn {a l u S} {d : E → Fin n → ℝ} (hd : SmOn d S) :
    SmOn (fun z ↦ repair a l u (d z.2) z.1)
      $ univ ×ˢ S := by
  simp [repair_eq_sum_coordinate a l u $ d _]
  exact .sum fun j _ ↦ ((contDiffOn_pi.mp hd j).comp contDiffOn_snd fun _ ↦ And.right).mul
    ((repair_contDiff a l u _).comp contDiff_fst).contDiffOn
variable (lam a b : ℝ) {S} {C : E → ℝ} {d : E → Debt} (hC : SmOn C S) (hd : SmOn d S) (hCn : ∀ p ∈ S, C p ≠ 0)
include hC hd hCn
theorem deltaV_joint_contDiffOn :
    SmOn (fun z ↦ deltaV lam (C z.2) a b (d z.2) z.1)
      $ univ ×ˢ S :=
  repair_joint_contDiffOn (d := (angularDebt _ $ d ·)) $ by
    simp [angularDebt, contDiffOn_pi, forall_fin_succ]
    and_intros
    all_goals fun_prop (disch := simp_all)
theorem gamma_joint_contDiffOn :
    SmOn (fun z ↦ gamma lam (C z.2) a b (d z.2) z.1)
      $ univ ×ˢ S :=
  repair_joint_contDiffOn (d := (axialDebt _ $ d ·)) $ by
    simp [axialDebt, contDiffOn_pi]
    and_intros
    all_goals fun_prop (disch := simp_all)
end FiveRowRank

-- === NavierStokes.FiveProfileMoments ===
namespace FiveProfileMoments
open Finset JetBounds LinearMap Metric UniformAngularReset AngularMomentReset Fin
export TerminalCompensation (Patch lower upper bump lower_gt_left lower_lt_upper upper_lt_right
  intervals_separated bump_contDiff bump_tsupport bump_support_patch correction correction_contDiff
  correction_support correction_tsupport weighted_integrable squareMoment
  weighted_correction_integrable correction_square_moment momentMatrix
  momentMatrix_det_ne_zero matrixEquiv matrixEquiv_apply correction_iteratedDeriv
  correction_derivative_bound weighted_correction_sq_integrable)
abbrev Coeff := (Fin 2 → ℝ) × R3
abbrev Debt := Fin 5 → ℝ
def GoodExponent (b : ℝ) := b ≠ -1 / 2 ∧ b ≠ 1 / 2 ∧ b ≠ 3 / 2
variable (P : Patch)
section
variable (c : Coeff)
def u := correction P.leftHalf c.1
def e := correction P.rightHalf c.2
variable {x : ℝ} (hx : x ∉ Ioo P.left P.right)
include hx
theorem u_zero_outside : u P c x = 0 :=
  image_eq_zero_of_notMem_tsupport (hx $ Ioo_subset_Ioo_right P.rightHalf.ordered.le $ correction_tsupport _ _ ·)
theorem e_zero_outside : e P c x = 0 :=
  image_eq_zero_of_notMem_tsupport (hx $ Ioo_subset_Ioo_left P.leftHalf.ordered.le $ correction_tsupport _ _ ·)
end
variable (b A G : ℝ) (c : Coeff)
def normalizedDensity (x : ℝ) : Coeff :=
  let U := u P c x
  let E := e P c x
  (![U, x ^ (b + 1 / 2) * U],
    ![x ^ (1 / 2 : ℝ) * E, x ^ b * E + 1 / 2 * E ^ 2 - U ^ 2,
      x ^ (b - 1) * E + 1 / 2 * (x ^ (-1 : ℝ) * E ^ 2)])
def normalizedMap : Coeff :=
  (fun i ↦ ∫ x, (normalizedDensity P b c x).1 i,
    fun i ↦ ∫ x, (normalizedDensity P b c x).2 i)
theorem spatial_jet_bound k :
    ∃ C, 0 < C ∧ ∀ c x,
      |iteratedDeriv k (u P c) x| ≤ C * norm c ∧ |iteratedDeriv k (e P c) x| ≤ C * norm c := by
  choose CU hCU hU using @correction_derivative_bound 2 P.leftHalf k
  choose CE hCE hE using @correction_derivative_bound 3 P.rightHalf k
  use CU + CE + 1, by linarith
  intro c x
  unfold u e
  constructor
  all_goals nlinarith [hU c.1 x, hE c.2 x, norm_fst_le c, norm_snd_le c, norm_nonneg c]
theorem exists_normalized_repair (hb : GoodExponent b) :
    ∃ g ε C, 0 < ε ∧ 0 < C ∧
      SmOn g (ball 0 ε) ∧
      ∀ d ∈ ball (0 : Coeff) ε,
        normalizedMap P b (g d) = d ∧ ‖g d‖ ≤ C * norm d ∧
        ∀ x, 0 < x → 0 < x ^ b + e P (g d) x := by
  let B := (matrixEquiv P.leftHalf ![0, b + 1 / 2] ?_).prodCongr $ matrixEquiv P.rightHalf ![1 / 2, b, b - 1] ?_
  let A : LinR Coeff _ := (compL ℝ Coeff R3 Coeff $ inr ℝ _ _).comp $ (diagQuadraticCLM
      ![0, squareMoment P.rightHalf 0 / 2, squareMoment P.rightHalf (-1) / 2]).bilinearComp (.snd ℝ _ _) (.snd ℝ _ _) -
    (diagQuadraticCLM ![0, squareMoment P.leftHalf 0, 0]).bilinearComp (.fst ℝ _ _) (.fst ℝ _ _)
  choose β hbq hinv using B.symm.toContinuousLinearMap.bound
  choose r hr hsmall using exists_pos_mul_lt one_pos $ 4 * β * norm A
  choose g hg hgeq hglip using exists_smooth_solver_on_ball B A β _ r hbq hr hinv le_rfl hsmall.le
  choose D hD hjet using spatial_jet_bound P 0
  have := P.rightHalf.left_pos
  choose m hm hmin using isCompact_Icc.exists_forall_le' (s := Icc P.rightHalf.left P.rightHalf.right) (by fun_prop (disch := grind)) fun x hx ↦ rpow_pos_of_pos (by grind) b
  use g, r / (4 * β) ⊓ m / (4 * β * D), 2 * β, by positivity, by positivity, hg.mono $ ball_subset_ball $ by grind
  intro d hd
  choose heq hnorm using hgeq d $ ball_subset_ball (by grind) hd

  use .trans (by
    have h {n} Q (c : Fin n → ℝ) := correction_square_moment Q 0 c
    simp at h
    have h0 {n} Q (c : Fin n → ℝ) := weighted_correction_integrable Q 0 c
    have hs {n} Q (c : Fin n → ℝ) := weighted_correction_sq_integrable Q 0 c
    simp at h0 hs
    unfold quadraticMap normalizedMap normalizedDensity u e
    ext i
    all_goals fin_cases i
    all_goals simp +zetaDelta (maxDischargeDepth := 4) [matrixEquiv_apply, diagQuadraticCLM,
      correction_square_moment, sum_univ_three, h, integral_add, integral_sub, integral_const_mul,
      Integrable.const_mul, weighted_correction_sq_integrable, weighted_correction_integrable, hs]
    all_goals ring) heq, hnorm
  intro x hx
  have := (hjet (g d) x).2
  simp at this
  by_cases he : e P (g d) x = 0
  positivity
  linarith [neg_le_of_abs_le this, hmin x $ correction_support _ _ he, mul_le_mul_of_nonneg_left hnorm hD.le, (lt_div_iff₀ $ by positivity).1 $ lt_of_lt_of_le (mem_ball_zero_iff.1 hd) $ min_le_right ..]
  all_goals simp [Injective, forall_fin_succ]
  all_goals grind [GoodExponent]
def profileChangeDensity (U E dU dE : Rfn) (x : ℝ) : Debt :=
  ![U x + dU x - U x,
    sqrt (2 * x) * (E x + dE x - E x),
    (U x + dU x) * sqrt (2 * x) * (E x + dE x) - U x * sqrt (2 * x) * E x,
    (U x + dU x) ^ 2 - (E x + dE x) ^ 2 / 2 - (U x ^ 2 - E x ^ 2 / 2),
    ((E x + dE x) ^ 2 - E x ^ 2) / (2 * x)]
def physicalDensity :=
  profileChangeDensity (fun _ ↦ G) (A * · ^ b) (A * u P c ·) (A * e P c ·)
def physicalMoments :=
  fun i ↦ ∫ x, physicalDensity P b A G c x i
def physicalDebt (z : Coeff) : Debt :=
  ![A * z.1 0, sqrt 2 * A * z.2 0,
    sqrt 2 * A ^ 2 * z.1 1 + G * (sqrt 2 * A * z.2 0),
    2 * G * A * z.1 0 - A ^ 2 * z.2 1, A ^ 2 * z.2 2]
def normalizedDebt (d : Debt) :=
  (![d 0 / A, (d 2 - G * d 1) / (sqrt 2 * A ^ 2)],
    ![d 1 / (sqrt 2 * A), (2 * G * d 0 - d 3) / A ^ 2, d 4 / A ^ 2])
theorem physical_normalized_debt (hA : A ≠ 0) d :
    physicalDebt A G (normalizedDebt A G d) = d := by
  unfold physicalDebt normalizedDebt
  ext i
  fin_cases i
  all_goals simp [field]
theorem physicalDensity_eq i :
    let F := physicalDensity P b A G c
    Integrable (F · i) ∧ ∫ x, F x i = physicalDebt A G (normalizedMap P b c) i := by
  have h {n} Q (c : Fin n → ℝ) := And.intro (weighted_correction_integrable Q 0 c) $ weighted_correction_sq_integrable Q 0 c
  simp at h
  have hN x : physicalDensity P b A G c x = physicalDebt A G (normalizedDensity P b c x) := by
    ext i
    unfold physicalDensity physicalDebt profileChangeDensity normalizedDensity
    simp
    by_cases hx : x ∈ Ioo P.left P.right
    · have : u P c x * e P c x = 0 := by
        by_contra hn
        exact lt_asymm (correction_tsupport _ _ $ subset_tsupport _ $ right_ne_zero_of_mul hn).1 (correction_tsupport _ _ $ subset_tsupport _ $ left_ne_zero_of_mul hn).2
      have hx := lt_trans P.left_pos hx.1
      cases mul_eq_zero.1 this
      all_goals simp [*, sqrt_eq_rpow, rpow_add hx, rpow_sub_one hx.ne', rpow_neg_one]
      all_goals ring
    simp [u_zero_outside, e_zero_outside, hx]
  simp [hN]
  unfold physicalDebt normalizedMap normalizedDensity u e
  fin_cases i
  all_goals simp (maxDischargeDepth := 4) [integral_add, integral_neg, integral_const_mul, Integrable.const_mul, weighted_correction_integrable, weighted_correction_sq_integrable, sub_eq_add_neg, h]
theorem physicalDensity_zero_outside {x}
    (hx : x ∉ Ioo P.left P.right) : physicalDensity P b A G c x = 0 := by
  unfold physicalDensity profileChangeDensity
  simp [u_zero_outside, e_zero_outside, hx]
theorem physicalDensity_integrable i :
    Integrable (physicalDensity P b A G c · i) :=
  (physicalDensity_eq ..).1
variable {d : ℝ → Debt}
theorem normalizedDebt_contDiffOn {S A G} (hA : SmOn A S) (hG : SmOn G S) (hd : SmOn d S) (hAn : ∀ p ∈ S, A p ≠ 0) :
    SmOn (fun p ↦ normalizedDebt (A p) (G p) $ d p) S := by
  simp [normalizedDebt, contDiffOn_prod_iff, contDiffOn_pi, forall_fin_succ]
  and_intros
  all_goals fun_prop (disch := simp_all)
theorem smooth_solver_jet_bound {g : Coeff → Coeff} {r} (hr : 0 < r)
    (hg : SmOn g $ ball 0 r) N :
    ∃ B, 0 < B ∧ ∀ k ≤ N, ∀ z ∈ closedBall 0 (r / 2),
      ‖jDeriv k g z‖ ≤ B := by
  choose B hB h using compact_jet_bound isOpen_ball hg (isCompact_closedBall ..) (closedBall_subset_ball $ half_lt_self hr) N
  use B, by linarith, fun k hk z hz ↦ h z hz k hk
def jetEval {n} (k : ℕ) (x : ℝ) (L : LinR Coeff (Fin n → ℝ)) : LinR Coeff ℝ :=
  (toContinuousLinearMap $ (dotProductBilin ℝ ℝ).flip (fun i ↦ iteratedDeriv k (bump P i) x)).comp L
variable (k : ℕ) (x : ℝ) (c : Coeff)
theorem uJetEval_apply :
    jetEval P.leftHalf k x (fst ℝ _ _) c = iteratedDeriv k (u P c) x :=
  (correction_iteratedDeriv _ _ k x).symm
theorem eJetEval_apply :
    jetEval P.rightHalf k x (snd ℝ _ _) c = iteratedDeriv k (e P c) x :=
  (correction_iteratedDeriv _ _ k x).symm
theorem local_profile_change {b A G c U E}
    (hU : ∀ x ∈ Ioo P.left P.right, U x = G)
    (hE : ∀ x ∈ Ioo P.left P.right, E x = A * x ^ b) x :
    profileChangeDensity U E (A * u P c ·) (A * e P c ·) x =
      physicalDensity P b A G c x := by
  by_cases hx : x ∈ Ioo P.left P.right
  all_goals simp [physicalDensity, profileChangeDensity, hU, hE, u_zero_outside, e_zero_outside, hx]
theorem compact_normalizedDebt_jets S (hS : IsCompact S) {A G : Rfn} (hA : Sm A) (hG : Sm G) (hAn : ∀ p, A p ≠ 0) N :
    ∃ K, 0 < K ∧ ∀ d, Sm d → ∀ D, 0 ≤ D →
      FiniteJetBound N d S D →
      FiniteJetBound N (fun p ↦ normalizedDebt (A p) (G p) $ d p) S (K * D) := by
  let e0 p := ∑ i, smulRightL ℝ Debt Coeff
    (proj i) (normalizedDebt (A p) (G p) $ Pi.single i 1)
  have : Sm e0 := .sum fun i _ ↦ (smulRightL ℝ Debt Coeff $ proj i).contDiff.comp $ contDiffOn_univ.mp $ normalizedDebt_contDiffOn hA.contDiffOn hG.contDiffOn contDiffOn_const fun p _ ↦ hAn p
  choose B hB hFb using compact_jet_bound isOpen_univ this.contDiffOn hS (subset_univ _) N
  use 2 ^ N * B, by positivity
  intro d hd D hD hdb p hp n hn
  convert le_trans (bilinear_jet_bound_at (.id ℝ _) this.contDiffAt hd.contDiffAt hn (hFb p hp) $ hdb p hp) ?_ using 4
  rfl
  ext i
  all_goals simp [e0, sum_univ_succ, normalizedDebt]
  all_goals ring
end FiveProfileMoments

end

-- === NavierStokes.PhaseJetBounds ===
namespace PhaseJetBounds
open scoped InnerProductSpace
open GrowingMode MovingFrameODE PhaseEstimates PrimaryODE PrimaryODE.FrameData ViscousPropagator PiLp PhaseCalculus WeightedJets
variable {b M : ℝ}
open Domain

open PolynomialJets
variable {ι : Type*}
structure PhaseFamily (ι : Type*) where
  epsilon : ι → ℝ
  p : ι → ℝ
  pz : ι → ℝ
  x0 : ι → ℝ
  F : ι → SlowPoint → ℝ
  G : ι → SlowPoint → ℝ
namespace PhaseFamily
variable (a : PhaseFamily ι) (i : ι) (z : SlowPoint × ℝ)
def normal :=
  phaseNormal (epsilon a i) (p a i) (pz a i) (x0 a i) (F a i) (G a i) z
def velocity :=
  normalSlotDerivative (epsilon a i) (p a i) (pz a i) (F a i) (G a i) z.1
def shear :=
  shearVector (F a i) (G a i) z.1
theorem polynomial_jets D
    {V : ι → Set ℝ} (hV : ∀ i, IsOpen $ V i)
    (hF : PolynomialJets D a.F) (hG : PolynomialJets D a.G)
    {r M} (hr : 0 < r) (hM : 1 ≤ M)
    (hconstant : ∀ i, |epsilon a i| ≤ M ∧ |p a i| ≤ M ∧ |pz a i| ≤ M ∧ |x0 a i| ≤ M)
    (hR : ∀ i, ∀ q ∈ carrier D i, r ≤ abs q.1 ∧ abs q.1 ≤ M)
    (hslot : ∀ i, ∀ v ∈ V i, abs v ≤ M * scale D i) :
    PolynomialJets (slot D hV) a.normal ∧
      PolynomialJets (slot D hV) a.velocity ∧
      PolynomialJets (slot D hV) a.shear := by
  choose h1 h2 h3 h4 using hconstant
  have hpR :=
    linear (fst ℝ ℝ R2) (m := 0) hM fun i q hq ↦ by simpa using (hR i q hq).2
  have hP w := lift_slot (add (mul_unit (const_uniform _ h2) $ directional hF w) $ mul_unit (const_uniform _ h3) $ directional hG w) hV
  let e : SlowPoint := (1, 0, 0)
  have hZ := hP (0, 0, 1)
  have hv := slot_snd (hV := hV) (m := 1) hM fun i v hv ↦ by simpa using hslot i v hv
  exact ⟨congr_values (clm (prodMk (sub (const_uniform _ h4) $ mul_unit hv $ hP e) $ clm (prodMk (mul_unit (const_uniform _ h2) $ lift_slot (inv hpR hr (hR · · · |>.1))  hV) $ sub (const_uniform _ h3) $ mul_unit (mul_unit (const_uniform _ h1) hv) hZ) pairCLM) packCLM) fun _ _ ↦ rfl,
    clm (prodMk (neg $ hP e) $ clm (prodMk (const_fixed 0) $ mul_unit (neg $ const_uniform _ h1) hZ) pairCLM) packCLM, lift_slot (clm (prodMk (mul_unit hpR $ directional hF e) $ directional hG e) pairCLM)  hV⟩
def frameData
    (lam c0 u ell ν : ι → ℝ) i :=
  ofNormalLocal (normal a i) (velocity a i)
    (F a i ·.1) (shear a i)
    (referenceEigenvalue (lam i) (u i) (ell i) ·.2)
    (referenceProfile (c0 i) (u i) (ell i) ·.2)
    (referenceProfileRate (u i) (ell i) ·.2)
    fun _ ↦ ν i
end PhaseFamily
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {D : Domain ι (Q × ℝ)}
structure FrameJets (D : Domain ι $ Q × ℝ) (d : ι → FrameData Q) : Prop where
  beta : PolynomialJets D fun i ↦ beta $ d i
  betaDot : PolynomialJets D fun i ↦ betaDot $ d i
  rho : PolynomialJets D fun i ↦ rho $ d i
  rhoDot : PolynomialJets D fun i ↦ rhoDot $ d i
  rotation : PolynomialJets D fun i ↦ rotation $ d i
  F : PolynomialJets D fun i ↦ F $ d i
  shear : PolynomialJets D fun i ↦ shear $ d i
  K : PolynomialJets D fun i z ↦ frame (d i) z 0
  N : PolynomialJets D fun i z ↦ frame (d i) z 1
  invDenom : PolynomialJets D fun i z ↦ (1 + (d i).rho z ^ 2)⁻¹
  eigenvalue : PolynomialJets D fun i ↦ eigenvalue $ d i
  eigenvector : PolynomialJets D fun i ↦ eigenvector $ d i
  invEigenvector : PolynomialJets D fun i z ↦ ((d i).eigenvector z)⁻¹
  eigenRate : PolynomialJets D fun i ↦ eigenRate $ d i
  viscosity : PolynomialJets D fun i ↦ viscosity $ d i
namespace FrameJets
variable {d : ι → FrameData Q} (h : FrameJets D d)
include h
theorem coefficient j :
    PolynomialJets D fun i ↦ coefficient (d i) j := by
  rcases h with ⟨-, -, rho, rhoDot, rotation, F, shear, K, N, invDenom, eigenvalue, eigenvector, invEigenvector, eigenRate, viscosity⟩
  have h2 := mul_unit (mul_unit (const_fixed 2) F) $ clm N $ proj 2 _ 0
  have hr := mul_unit rho rotation
  apply congr_values $ add (add (smul_unit (const_fixed 2⁻¹) $ add (add (add (smul_unit (mul_unit (mul_unit rho $ sub (inner K shear) rhoDot) invDenom) $ const_fixed $ modalOperator 0 0 1 1 1 1) $ smul_unit (mul_unit eigenvector $ sub (mul_unit (sub h2 hr) invDenom) $ mul_unit eigenvalue invEigenvector) $ const_fixed $ modalOperator 0 0 1 (-1) 1 $ -1) $ smul_unit (mul_unit (sub (add (neg $ add h2 $ inner N shear) hr) $ mul_unit eigenvalue eigenvector) invEigenvector) $ const_fixed $ modalOperator 0 0 1 1 (-1) $ -1) $ smul_unit eigenRate $ const_fixed $ modalOperator 0 0 (-1) 1 1 $ -1) $ smul_unit eigenvalue $ const_fixed $ modalOperator 1 0 0 0 0 0) $ smul_unit viscosity $ const_fixed $ modalOperator 0 (j ^ 2) 0 0 0 0
  intro i z
  unfold FrameData.coefficient damping error11 error12 error21 error22 modal11 modal12 modal21 modal22 errorA errorB errorC coeff11 coeff12 coeff21
  ext w k
  fin_cases k
  all_goals simp
  all_goals ring
theorem forcing :
    PolynomialJets D fun i ↦ forcingMap $ d i :=
  clm (prodMk (smul_unit h.invDenom $ sub (smul_unit h.rho $ clm h.K forcingTail) $ const_fixed $ EuclideanSpace.proj 0) $ smul_unit (neg $ invEigenvector h) $ clm h.N forcingTail) forcingRows
end FrameJets
theorem radius_bounds s : 1 ≤ sqrt (1 + s ^ 2) ∧
    sqrt (1 + s ^ 2) ≤ 1 + abs s :=
  ⟨by simp [sq_nonneg], sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs s, abs_nonneg s]⟩⟩

end PhaseJetBounds

end NavierStokes
end
