import PDE.Evolution.Periodization

/-!
# Edge extensions with flat weights

Rotations in polar charts with jet readouts, and extension of smooth fields across a window edge
with flat weights and controlled growth.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
open scoped ContDiff Topology InnerProductSpace
namespace NavierStokes
open ProblemStatement WeightedClasses GaussianTailFlat PhysicalClassBounds

noncomputable section
open Function Filter
namespace PhysicalPolarChart
open PhysicalGraphBounds ContinuousLinearMap PolarCharts Real

theorem rotationMap_smul {c : ℝ} (hc : 0 < c) p :
    rotationMap (c • p) = rotationMap p := by
  simp [rotationMap, radius_smul hc]; field_simp

end PhysicalPolarChart
-- === NavierStokes.WaveEdgeExtension ===
namespace WaveEdgeExtension
open Set FlatCutoff Real WeightedRadialPrimitive Polynomial Asymptotics
variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] {a b cL cR : ℝ} [NormedAddCommGroup E] [NormedSpace ℝ E] (ρ : D → ℝ)
def window (ρ : D → ℝ) a b :=
  {x | a < ρ x ∧ ρ x < b}
def windowDomain (Ω : Set D) ρ a b :=
  Ω ∩ window ρ a b
def extension ρ a b (f : D → E) x :=
  by classical exact if x ∈ window ρ a b then f x else 0
def logCoordinate (ρ : D → ℝ) a x :=
  logPosition a $ ρ x
def flatWeight a b cL cR x :=
  zeta cL cR (logLength a b) $ logCoordinate ρ a x
def edgeGrowth a b x :=
  max 1 (delta (logLength a b) $ logCoordinate ρ a x)⁻¹
open HasFDerivAt ContDiffAt WeightedJets IsBigO HasFTaylorSeriesUpToOn IsOpen in
/-- A jet certificate with the flat edge weight gives a smooth zero extension. -/
theorem extension_of_jets {ι} {C : JetContext ι D} {w r} {f : ι → D → E}
    (hf : WeightedJets C w r f) (i : ι) {Ω ρ P B}
    (hΩ : IsOpen Ω) (hρ : SmOn ρ Ω) (hP : ContinuousOn P Ω)
    (ha : 0 < a) (_hab : a < b) (hcL : 0 < cL) (hcR : 0 < cR)
    (hsub : windowDomain Ω ρ a b ⊆ C.carrier i) (hB : 0 ≤ B)
    (hg : ∀ x, C.growth i x = B * edgeGrowth ρ a b x)
    (hw : ∀ x, w i x = sqrt (flatWeight ρ a b cL cR x) * P x) :
    SmOn (extension ρ a b (f i)) Ω := by
  refine contDiffOn $ (hasFTaylorSeriesUpToOn_top_iff' le_rfl).2 ⟨fun x _ ↦ by
    unfold extension
    split_ifs
    all_goals rfl, fun n x hx ↦ hasFDerivWithinAt (f := extension ρ a b $ jDeriv n $ f i) ?_⟩
  rcases hρ.contDiffAt_open hΩ hx with hr
  unfold extension
  split_ifs with hi
  exact congr_of_eventuallyEq (iteratedFDeriv_right (smoothAt hf i x $ hsub ⟨hx, hi⟩)
    $ by simp).differentiableAt_one.hasFDerivAt $
    mem_of_superset (continuousAt hr $ mem_nhds isOpen_Ioo hi) fun y hy ↦ ite_eq_left hy
  by_cases hxab : ρ x ∈ Icc a b
  swap
  apply hasFDerivAt_zero_of_eventually_const
  filter_upwards [continuousAt hr $ isClosed_Icc.compl_mem_nhds hxab] with y hy using ite_eq_right (hy $ Ioo_subset_Icc_self ·)
  choose A hA N hb using bounds hf n
  let p : ℝ[X] := (1 + X) ^ N
  rcases mul_nonneg (mul_nonneg hA $ rpow_nonneg (C.scale_pos i).le $ -r n) $ pow_nonneg hB N with hX
  refine .of_isLittleO (f' := 0) $ trans_isLittleO (of_bound (A * C.scale i ^ (-r n) * B ^ N * (|P x| + 1)) ?_) $ isLittleO $ ((polynomialEdge_hasDerivAt (half_pos hcL) p _).mul $ (polynomialEdge_hasDerivAt (half_pos hcR) p _).comp_const_sub (logLength a b) _).comp_hasFDerivAt x ((div_const hr a).diffAt.log $ by grind).hasFDerivAt
  filter_upwards [mem_nhds hΩ hx, (hP.continuousAt_open hΩ hx).eventually_lt_const $ lt_add_of_le_of_pos (le_abs_self _) one_pos] with y hy hp
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hxab with h | h | h
  rotate_right
  cases hi h
  all_goals
    simp [*, logLength, ← abs_mul]
    split_ifs with hyw
    have : edgeGrowth ρ a b y ^ N * sqrt (flatWeight ρ a b cL cR y) ∈ Icc 0 (polynomialEdge (cL / 2) p (log $ ρ y / a) * polynomialEdge (cR / 2) p (log (b / a) - log (ρ y / a))) := by
      rcases logPosition_mem ha hyw with ht
      unfold edgeGrowth flatWeight logCoordinate logPosition logLength delta at *
      constructor
      positivity
      rw [sqrt_eq_rpow, zeta_rpow ht]
      simp [polynomialEdge, zeta, p, inv_mul_eq_div]
      rw [mul_mul_mul_comm, ← mul_pow]
      gcongr
      exact le_of_lt $ zeta_pos _ _ ht
      grind [inv_pos, mul_pos (inv_pos_of_pos ht.1) $ inv_pos_of_pos $ sub_pos.2 ht.2]
    specialize hb i y (hsub ⟨hy, hyw⟩) n le_rfl
    simp_all only [mul_pow]
    nlinarith [mul_nonneg hX this.1, mul_nonneg hX $ abs_nonneg $ P x, le_trans this.2 $ le_abs_self _]
    simp
    positivity
end WaveEdgeExtension
namespace PhysicalPolarChart
open Real PolarCharts
variable {a : ℝ} (ha : 0 < a) {j : Index} {Y : Plane} (hY : Y ∈ chartDomain a j)
include ha hY
theorem chart_radius_pos : 0 < radius Y := by
  simpa [radius_rotate] using radius_pos_of_fst_pos $ lt_trans (div_pos ha four_pos) hY
end PhysicalPolarChart
end
end NavierStokes
