import PDE.JetAlgebra.DiagonalResidual
import PDE.JetAlgebra.HolomorphicExtension

/-!
# Flat edge weights and periodic primitives

Jet bounds for flat-edge weighted fields near a boundary, periodic and zero-mean primitives,
compact cutoffs and extended primitives, positive maps, and log-annulus weights.
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped ContDiff Topology
open Filter Function MeasureTheory Set Real FlatCutoff HeatProfileExtension JetBounds

-- === NavierStokes.EdgeWeightJets ===
namespace EdgeWeightJets
open Polynomial Finset ContinuousLinearMap ContinuousOn
variable {d : ℝ} {E : Type*} {S}

theorem edge_div_pow_eq_polynomial :
    (fun x ↦ edge c x / x ^ j) = polynomialEdge c (X ^ j) := by
  simpa using polynomialEdge_div_pow c 1 j
theorem edge_smul_iteratedFDeriv_bound_on [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V} {B : E × ℝ → F} {c} (hc : 0 < c) j
    (hV : IsOpen V) (hB : SmOn B V) (hS : IsCompact S) n (hSV : S ×ˢ Icc 0 d ⊆ V) :
    ∃ C, 0 < C ∧ ∃ N, ∀ i ≤ n, ∀ p ∈ S, ∀ x, 0 < x → x ≤ d →
      ‖jDeriv i (fun y ↦ (edge c y.2 / y.2 ^ j) • B y) (p, x)‖ ≤ C * edge c x / x ^ N := by
  let P := jetPolynomial c $ X ^ j
  let N := (Finset.Iic n).sup $ natDegree ∘ P
  choose D hD1 hD using ((hS.prod isCompact_Icc).bddAbove_image
    $ continuousOn_finsetSum _ fun m _ ↦ ((continuousOn_iteratedFDeriv hB hV $ nat_le_infty m).mono hSV).norm.add ((reflect N $ P m).continuous.comp_continuousOn continuousOn_snd).abs).exists_ge 1
  use 2 ^ n * D ^ 2, by positivity, N
  intro i hi p hp x hx hxd
  have hD' k (hk : k ≤ n) := le_trans (single_le_sum (by simp [add_nonneg]) $ mem_Iic.2 hk) $ hD _ ⟨(p, x), by grind, rfl⟩
  refine (smul_jet_bound_at ((edge_div_pow_contDiff hc j).comp contDiff_snd).contDiffAt
    (hB.contDiffAt $ hV.mem_nhds $ hSV $ by grind) hi
    (A := D * x⁻¹ ^ N * edge c x) ?_
 fun k hk ↦ le_trans (by simp) $ hD' k hk).trans_eq $ by ring
  intro k hk
  apply le_trans (precomp_contraction_at (snd ℝ E ℝ) (norm_snd_le ..) (edge_div_pow_contDiff hc j).contDiffAt)
  have := invertibleOfNonzero hx.ne'
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, edge_div_pow_eq_polynomial, iteratedDeriv_polynomialEdge hc, coe_snd', polynomialEdge, ← eval₂_id, ← eval₂_reflect_mul_pow _ x⁻¹ N _ $ le_sup (f := natDegree ∘ P) $ by grind]
  have := edge_nonneg c x
  simp [abs_of_pos hx, abs_of_nonneg this]
  gcongr
  exact le_trans (by simp) $ hD' k hk
end EdgeWeightJets

-- === NavierStokes.RadialModulation ===
namespace RadialModulation
variable (A : PrimitiveProfile) (z : PhasePoint) (n : ℝ) (q : Rfn)
def periodicPrimitive θ := intervalIntegral q 0 θ volume
def zeroMeanPrimitive θ :=
  periodicPrimitive q θ - intervalIntegral (periodicPrimitive q) 0 1 volume
end RadialModulation
-- === NavierStokes.ParametricModulation ===
namespace ParametricModulation
open RadialModulation ParametricRephase
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (q : P × ℝ → ℝ) {K U : Set P}
structure CompactCutoff (K U : Set P) where
  value : P → ℝ
  smooth : Sm value
  neighborhood : Set P
  contains : K ⊆ neighborhood
  subset_domain : neighborhood ⊆ U
  one_on : ∀ p ∈ neighborhood, value p = 1
  zero_near : ∀ p, p ∉ U → GermEq p value (fun _ ↦ 0)
theorem exists_compactCutoff (K U : Set P) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    Nonempty $ CompactCutoff K U := by
  choose f hsupp hf hrange using hU.exists_contDiff_support_eq
  choose δ hdq hdf using hK.exists_forall_le' hf.continuous.continuousOn fun p hp ↦ lt_of_le_of_ne (hrange $ mem_range_self p).1 $ by grind [mem_support]
  use fun p ↦ smoothTransition $ 4 * f p / δ - 1, by
      unfold Sm
      fun_prop, {p | δ / 2 < f p}, by
      grind, by
          grind [mem_support], fun p hp ↦ smoothTransition.one_of_one_le $ by
                field_simp
                grind, fun p hp ↦
              (hf.continuous.continuousAt.eventually $ gt_mem_nhds $ show f p < δ / 4 by aesop).mono fun y hy ↦ smoothTransition.zero_of_nonpos $ by
                field_simp
                grind
def centeredSource (f : P × ℝ → ℝ) (m c : P → ℝ) (z : P × ℝ) :=
  c z.1 * (f z - m z.1)
def extendedPrimitive (χ : CompactCutoff K U)
    f m c (z : P × ℝ) :=
  χ.value z.1 * zeroMeanPrimitive (fun θ ↦ centeredSource f m c (z.1, θ)) z.2
attribute [local simp] extendedPrimitive zeroMeanPrimitive centeredSource periodicPrimitive
theorem primitive_smoothOn (hU : IsOpen U) (hq : SmOn q $ U ×ˢ univ) : SmOn (fun z ↦ ∫ θ in 0..z.2, q (z.1, θ)) $ U ×ˢ univ :=
  (contDiff_snd.contDiffOn.mul $ intervalIntegral_contDiffOn_of_joint (hU.prod isOpen_univ) (hq.comp (contDiff_fst.fst.prodMk $ contDiff_fst.snd.mul contDiff_snd).contDiffOn fun _ ↦ by grind) zero_le_one).congr fun z _ ↦ by simpa using (intervalIntegral.smul_integral_comp_mul_left (curry q z.1) z.2 (a := 0) (b := 1)).symm
section
variable {χ : CompactCutoff K U} {f : P × ℝ → ℝ} {m c} (hf : SmOn f $ U ×ˢ univ)
include hf
theorem extendedPrimitive_contDiff (hU : IsOpen U) (hm : Sm m) (hc : Sm c) :
    Sm $ extendedPrimitive χ f m c := by
  unfold extendedPrimitive 
  have hp := primitive_smoothOn (centeredSource f m c) hU $ by unfold centeredSource SmOn at *
                                                               fun_prop
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z.1 ∈ U
  exact χ.smooth.fst'.contDiffAt.mul $ (hp.sub $ (intervalIntegral_contDiffOn_of_joint hU hp zero_le_one).comp contDiff_fst.contDiffOn fun _ ↦ And.left).contDiffAt $ prod_mem_nhds (hU.mem_nhds hz) univ_mem
  exact contDiff_zero_fun.contDiffAt.congr_of_eventuallyEq $ by
      filter_upwards [(χ.zero_near _ hz).comp_tendsto continuousAt_fst] with w hw
      grind
theorem extendedPrimitive_periodic
    (hper : ∀ p ∈ U, Periodic (fun θ ↦ f (p, θ)) 1)
    (hm : ∀ p ∈ U, ∫ θ in 0..1, f (p, θ) = m p)
    p : Periodic (fun θ ↦ extendedPrimitive χ f m c (p, θ)) 1 := by
  by_cases hp : p ∈ U
  have hc : Continuous fun θ ↦ f (p, θ) := hf.continuousOn.comp_continuous (by fun_prop) $ by grind
  intro θ
  simp_all [(hper p hp).intervalIntegral_add_eq_add 0 θ hc.intervalIntegrable, hc.intervalIntegrable, add_mul]
  simp [(χ.zero_near p hp).eq_of_nhds]
theorem extendedPrimitive_hasDerivAt
    (hp : p ∈ K) :
    HasDerivAt (fun s ↦ extendedPrimitive χ f m c (p, s))
      (c p * (f (p, θ) - m p)) θ := by
  simpa [χ.one_on p $ χ.contains hp] using ((continuous_const.mul $ (hf.continuousOn.comp_continuous (by fun_prop) fun θ ↦ ⟨χ.subset_domain $ χ.contains hp, trivial⟩).sub continuous_const).integral_hasStrictDerivAt 0 θ).hasDerivAt
end
end ParametricModulation
open Metric
-- === NavierStokes.AnnularAuxiliary ===
namespace AnnularAuxiliary
open TransportPrimitive
def positiveMap a X :=
  a + cutoff (a / 2) a X * (X - a)
def transplant {α E : Type*} [AddCommGroup E] (base aux replacement : α → E) x :=
  base x + (replacement x - aux x)
end AnnularAuxiliary
-- === NavierStokes.ActiveAnnulusWeight ===
namespace ActiveAnnulusWeight
open EdgeWeightJets
variable {N} {E V : Type*} {c} {n} {X} [NormedAddCommGroup E] [NormedAddCommGroup V] [NormedSpace ℝ E] [NormedSpace ℝ V]
def weight c a b y := edge c (y-a) * edge 4 (b-y)
def edgeDistance (a b y : ℝ) := min 1 $ min (y-a) $ b-y
def radialWeight c a b X := if 0 < X then weight c a b $ log X else 0
attribute [local simp] weight radialWeight edge_of_nonpos edge_pos log_le_iff_le_exp le_log_iff_exp_le lt_log_iff_exp_lt log_lt_iff_lt_exp

theorem edge_mono_pos (hc : 0 ≤ c) (hx : 0 < x) (hxy : x ≤ y) :
    edge c x ≤ edge c y := by
  simp [edge_of_pos, hx, lt_of_lt_of_le hx hxy, neg_div]
  gcongr
theorem weight_smooth (hc : 0 < c) a b : Sm $ weight c a b :=
  ((edge_contDiff hc).comp $ by fun_prop).mul
    $ (edge_contDiff four_pos).comp $ by fun_prop
theorem edgeDistance_pos {a b y} (hy : y ∈ Ioo a b) : 0 < edgeDistance a b y :=
  by grind [edgeDistance]
theorem radialWeight_zero_left c b {a} (hX : X ≤ exp a) : radialWeight c a b X = 0 := by
  simp +contextual [hX]
theorem radialWeight_zero_right {c a b} (hX : exp b ≤ X) : radialWeight c a b X = 0 := by
  simp +contextual [hX]
theorem annulus_log (h : X ∈ Ioo (exp a) (exp b)) : 0 < X ∧ log X ∈ Ioo a b := by
  have := lt_trans (exp_pos a) h.1
  simp_all
theorem radialWeight_pos (hX : X ∈ Ioo (exp a) (exp b)) :
    0 < radialWeight c a b X := by
  have := annulus_log hX
  simp_all
theorem radialWeight_smooth (hc : 0 < c) a b : Sm $ radialWeight c a b :=
  contDiffOn_univ.1 $ Iio_union_Ioi_of_lt (exp_pos a) ▸ ContDiffOn.union_of_isOpen (contDiffOn_const.congr fun _x hx ↦ radialWeight_zero_left c b hx.le) (((weight_smooth hc a b).comp_contDiffOn $ contDiffOn_log.mono fun _ ↦ ne_of_gt).congr fun _x hx ↦ ite_eq_left hx) isOpen_Iio isOpen_Ioi
theorem edge_bound_to_weight (hd : 0 < g)
    (hy : y ∈ Ioo a b)
    (hw : edge c1 u * edge c2 v = w) (hA : C / edge c2 g ≤ A) (hC : 0 ≤ C := by positivity) (hu : edgeDistance a b y ≤ u := by simp [edgeDistance]) (hv : g ≤ v := by linarith) (hc2 : 0 ≤ c2 := by positivity) (hn : n ≤ N := by omega) :
    C * edge c1 u / u ^ n ≤ A * w / edgeDistance a b y ^ N := by
  have e1 := edgeDistance_pos hy
  have := edge_nonneg c1 u
  have := edge_nonneg c2 v
  have := edge_pos c2 hd
  grw [← le_trans (pow_le_pow_of_le_one e1.le inf_le_left hn) $ pow_le_pow_left₀ e1.le hu n, ← hw, ← hA, ← edge_mono_pos hc2 hd hv]
  field_simp
  rfl
/-- A smooth coefficient for a flat edge profile. Endpoint nonvanishing is needed for lower bounds. -/
structure EdgeFactor K c (T : E × ℝ → V) where
  coefficient : E × ℝ → V
  order : ℕ
  width : ℝ
  width_pos : 0 < width
  domain : Set $ E × ℝ
  domain_open : IsOpen domain
  boundary_mem : K ×ˢ {0} ⊆ domain
  smooth : SmOn coefficient domain
  identity : ∀ p ∈ K, ∀ x, 0 < x → x < width →
    T (p,x) = (edge c x / x ^ order) • coefficient (p,x)
open EdgeFactor

theorem compact_collar {K : Set E} (hK : IsCompact K) {U : Set (E × ℝ)}
    (hU : IsOpen U) (h0 : K ×ˢ {0} ⊆ U) {w} (hw : 0 < w) :
    ∃ d, 0 < d ∧ d < w ∧ d ≤ 1 ∧ K ×ˢ Icc 0 d ⊆ U := by
  obtain ⟨d, hd, hs⟩ := (hK.prod isCompact_singleton).exists_cthickening_subset_open hU h0
  refine ⟨min d (min (w / 2) 1), by positivity, by grind, by grind, ?_⟩
  rintro ⟨p,x⟩ ⟨hp,hx⟩
  exact hs $ Metric.closedBall_subset_cthickening (mk_mem_prod hp $ mem_singleton _) d $ by
    simp [Prod.dist_eq]
    grind

theorem EdgeFactor.collar {K : Set E} (hK : IsCompact K) {T : _ → V}
    (F : EdgeFactor K c T) (hne : ∀ p ∈ K, F.coefficient (p,0) ≠ 0) :
    ∃ d m, 0 < d ∧ d < width F ∧ 0 < m ∧
      K ×ˢ Icc 0 d ⊆ domain F ∧
      ∀ p ∈ K, ∀ x, 0 < x → x ≤ d → m * edge c x ≤ ‖T (p,x)‖ := by
  obtain ⟨d, hd, hdw, h1, hin⟩ := compact_collar hK
    (F.smooth.continuousOn.isOpen_inter_preimage F.domain_open isOpen_compl_singleton)
    (by rintro ⟨p,x⟩ ⟨hp,rfl⟩; exact ⟨boundary_mem F ⟨hp,rfl⟩, hne p hp⟩) F.width_pos
  have hdom := hin.trans inter_subset_left
  obtain ⟨m, hm, hmb⟩ := (hK.prod isCompact_Icc).exists_forall_le'
    (F.smooth.continuousOn.norm.mono hdom) fun q hq ↦ norm_pos_iff.2 (hin hq).2
  refine ⟨d, m, hd, hdw, hm, hdom, fun p hp x hx hxd ↦ ?_⟩
  have h := div_nonneg (edge_nonneg c x) (pow_pos hx F.order).le
  rw [identity F p hp x hx (hxd.trans_lt hdw), norm_smul, norm_of_nonneg h, mul_comm m]
  exact mul_le_mul (le_div_self (edge_nonneg ..) (pow_pos hx _) $ pow_le_one₀ hx.le $ hxd.trans h1)
    (hmb (p,x) ⟨hp,hx.le,hxd⟩) hm.le h
def leftChart a (T : E × ℝ → V) (q : E × ℝ) := T (q.1,a+q.2)
def rightChart b (T : E × ℝ → V) (q : E × ℝ) := T (q.1,b-q.2)
def logChart (q : ℝ × E) := (q.2, log q.1)
abbrev expChart (q : E × ℝ) : ℝ × E := (exp q.2, q.1)
/-- Logarithmic edge distance is the growth factor for jets on the positive annulus. -/
abbrev radialJetContext {E : Type*} (K : Set E) a b :=
  JetContext.unpatched (fun _ : Unit ↦ Ioo (exp a) (exp b) ×ˢ K)
    (fun _ z ↦ (edgeDistance a b $ log z.1)⁻¹) fun _ _z hz ↦
      (one_le_inv₀ $ edgeDistance_pos (annulus_log hz.1).2).2 $ min_le_left ..

abbrev RadialJets K c a b (f : ℝ × E → V) :=
  WeightedJets (radialJetContext K a b) (fun _ z ↦ radialWeight c a b z.1) 0 $ fun _ ↦ f
theorem radialPullback_jets (hK : IsCompact K) (hKd : UniqueDiffOn ℝ K)
    {a b} (hab : a < b) (hc : 0 < c) {f : ℝ × E → V} {O} (hO : IsOpen O)
    (hT : SmOn (f ∘ expChart) O) (hKO : K ×ˢ Icc a b ⊆ O)
    (FL : EdgeFactor K c $ leftChart a $ f ∘ expChart)
    (FR : EdgeFactor K 4 $ rightChart b $ f ∘ expChart) : RadialJets K c a b f := by
  let T := f ∘ expChart
  have hlog (q : ℝ × E) hq : SmAt logChart q :=
    contDiffAt_snd.prodMk $ contDiffAt_fst.log $ ne_of_gt hq
  let C := radialJetContext K a b
  have hchart : WeightedJets C 1 0 (fun _ ↦ logChart) :=
    (UniformlyBoundedJets.of_compact (ι := Unit)
      (isOpen_Ioi.preimage continuous_fst) (fun _ q hq ↦ (hlog q hq).contDiffWithinAt)
      (isCompact_Icc.prod hK) fun q hq ↦ lt_of_lt_of_le (exp_pos a) hq.1.1).restrict_growth
      (fun _ _ hx ↦ ⟨⟨Ioo_subset_Icc_self hx.1.1, hx.1.2⟩, trivial⟩) C.growth_ge_one
  refine (hchart.comp (u := fun _ ↦ T) (fun _ _ hx ↦
    hT.contDiffAt_open hO $ hKO ⟨hx.1.2, Ioo_subset_Icc_self (annulus_log hx.1.1).2⟩)
    (fun _ _ hx ↦ (radialWeight_pos hx.1.1).le) ?_).congr_germ fun _ z hz ↦ ?_
  swap
  filter_upwards [continuousAt_fst.eventually $ Ioi_mem_nhds (annulus_log hz.1.1).1] with y hy
  exact congrArg f $ Prod.ext (exp_log hy) rfl
  intro n
  have side {c} {T : _ → V} (hc : 0 < c) (F : EdgeFactor K c T) (hT : ∀ p ∈ K, ∀ x > 0, x ≤ b-a → SmAt T (p,x) := by exact fun p hp x hx hxd ↦ (hT.contDiffAt_open hO $ hKO ⟨hp, by grind⟩).comp _ $ by fun_prop) : ∃ d > 0, ∃ C > 0, ∃ N, ∀ i ≤ n, ∀ p ∈ K, ∀ x > 0, x ≤ d → ‖iteratedFDeriv ℝ i T (p,x)‖ ≤ C * edge c x / x^N := by
    obtain ⟨d, hd, hdw, _, hdom⟩ := compact_collar hK F.domain_open F.boundary_mem F.width_pos
    choose C hC N hbound using edge_smul_iteratedFDeriv_bound_on hc _
      F.domain_open F.smooth hK n hdom
    refine ⟨_,lt_min hd $ sub_pos.2 hab,C,hC,N,fun i hi p hp x hx hxd ↦ ?_⟩
    have hq : (p,x) ∈ K ×ˢ Ioo 0 F.width := ⟨hp,hx,by grind⟩
    rw [← iteratedFDerivWithin_eq_iteratedFDeriv (hKd.prod isOpen_Ioo.uniqueDiffOn) ((hT p hp x hx $ by grind).of_le $ nat_le_infty i) hq, iteratedFDerivWithin_congr (fun q hq ↦ identity F _ hq.1 _ hq.2.1 hq.2.2) hq]
    erw [iteratedFDerivWithin_eq_iteratedFDeriv (hKd.prod isOpen_Ioo.uniqueDiffOn) ((((edge_div_pow_contDiff hc _).comp contDiff_snd).contDiffAt.smul $ F.smooth.contDiffAt_open F.domain_open $ hdom ⟨hp,hx.le,by grind⟩).of_le $ nat_le_infty i) hq]
    exact hbound i hi p hp x hx $ by grind
  choose dl hdl CL hCL NL hL using side hc FL
  choose dr hdr CR hCR NR hR using side four_pos FR
  let d := dl ⊓ (dr ⊓ (b-a)/3)
  have ⟨hd, hgap⟩ : 0 < d ∧ 0 < b-a-d := by grind
  choose CM hCM hM using compact_jet_bound hO hT (hK.prod isCompact_Icc) hKO n
  have := edge_pos c hd
  have := edge_pos 4 hd
  let A := CL / edge 4 (b-a-d) ⊔ CR / edge c (b-a-d) ⊔ CM / edge c d / edge 4 d
  refine ⟨A, by positivity, NL + NR, ?_⟩
  rintro _ ⟨X,p⟩ ⟨⟨hX, hp⟩, _⟩ j hj
  choose hXp hy using annulus_log hX
  set y := log X
  have hb i (hi : i ≤ n) : ‖jDeriv i T (p, y)‖ ≤ A * weight c a b y / edgeDistance a b y ^ (NL+NR) := by
    by_cases hleft : y-a ≤ d
    have hh := hL i hi p hp _ (by grind) $ le_trans hleft inf_le_left
    simp [show leftChart a (f ∘ expChart) = fun q ↦ T ((0,a) + q) by
      ext ⟨p,x⟩
      simp [leftChart, T], iteratedFDeriv_comp_add_left] at hh
    exact le_trans hh $ edge_bound_to_weight hgap hy rfl $ le_sup_of_le_left le_sup_left
    by_cases hright : b-y ≤ d
    have hh := hR i hi p hp _ (by grind) $ le_trans hright $ le_trans inf_le_right inf_le_left
    let ρ : IsoR _ $ E × ℝ := { (LinearEquiv.refl ℝ E).prodCongr $ LinearEquiv.neg ℝ with norm_map' := by simp }
    rw [show rightChart b T = (fun q ↦ T $ q + (0,b)) ∘ ρ by
      ext q
      simp [rightChart,ρ,sub_eq_neg_add], ρ.norm_iteratedFDeriv_comp_right _ _ i] at hh
    simp [iteratedFDeriv_comp_add_right,ρ] at hh
    exact le_trans hh $ edge_bound_to_weight hgap hy (mul_comm _ _) $ le_sup_of_le_left le_sup_right
    exact le_trans (hM _ ⟨hp, Ioo_subset_Icc_self hy⟩ i hi) $ le_trans (by grw [← edge_mono_pos hc.le hd $ by grind]; field_simp; rfl) $ edge_bound_to_weight (n := 0) hd hy rfl le_sup_right
  exact (hb j hj).trans_eq <| by
    simp [C, radialWeight, hXp, y, div_eq_mul_inv]
    ring
end ActiveAnnulusWeight
end NavierStokes
end
