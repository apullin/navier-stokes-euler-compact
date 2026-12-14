import PDE.JetAlgebra.AnalyticJets
import PDE.Evolution.ParametricODE
import PDE.Evolution.HeatProfileExtension
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Weighted jet algebra

Radial splittings of normed spaces, jet bounds and their chain rules, jet contexts, uniformly
bounded weighted jet families and their algebra (sums, products, compositions, inverses).
-/

set_option autoImplicit true
set_option linter.unusedSectionVars false
noncomputable section
namespace NavierStokes
open scoped BigOperators ContDiff Topology
open Filter Function MeasureTheory Set ContinuousLinearMap Real
class RadialSplit (X : Type*) (Y : outParam Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  equiv : X ≃ₗᵢ[ℝ] (ℝ × Y)

namespace RadialSplit
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
instance split : RadialSplit (ℝ × Y) Y := ⟨.refl ℝ _⟩
instance associated : RadialSplit ((ℝ × X) × Y) (X × Y) :=
  ⟨LinearIsometryEquiv.prodAssoc ℝ ℝ X Y⟩

section
variable [RadialSplit X Y]
abbrev radiusLinear : LinR X ℝ := (fst ℝ ℝ Y).comp equiv.toContinuousLinearEquiv.toContinuousLinearMap
abbrev tailLinear : LinR X Y := (snd ℝ ℝ Y).comp equiv.toContinuousLinearEquiv.toContinuousLinearMap

end
variable [RadialSplit X Y]
section
variable (x : X)
def radius : ℝ := (equiv x).1
def tail : Y := (equiv x).2
end
def point (r : ℝ) (y : Y) : X := equiv.symm (r, y)
@[simp] theorem radius_split (x : ℝ × Y) : radius x = x.1 := rfl
@[simp] theorem radius_assoc (x : (ℝ × X) × Y) : radius x = x.1.1 := rfl
@[simp] theorem point_assoc r (y : X × Y) :
    (point r y : (ℝ × X) × Y) = ((r, y.1), y.2) := rfl
@[simp] theorem tail_split (x : ℝ × Y) : tail x = x.2 := rfl
@[simp] theorem tail_assoc (x : (ℝ × X) × Y) : tail x = (x.1.2, x.2) := rfl
@[simp] theorem point_split r y : (point r y : ℝ × Y) = (r, y) := rfl
section
variable (r : ℝ)
@[simp] theorem radius_point y : radius (point (X := X) r y) = r := by
  unfold radius point
  simp
@[simp] theorem tail_point y : tail (point (X := X) r y) = y := by
  unfold tail point
  simp
end
@[simp] theorem point_eta (x : X) : point (radius x) (tail x) = x := by
  unfold point radius tail
  simp

section
variable (x y : X)
@[simp] theorem radius_add : radius (x + y) = radius x + radius y := by
  unfold radius
  simp

@[simp] theorem tail_add : tail (x + y) = tail x + tail y := by
  unfold tail
  simp

end
@[simp] theorem point_smul c (r : ℝ) y :
    c • point (X := X) r y = point (c * r) (c • y) := by
  simp [point, ← map_smul]

@[simp] theorem point_add (a b : ℝ) y z :
    point (X := X) a y + point b z = point (a + b) (y + z) := by
  simp [point, ← map_add]

@[fun_prop] theorem continuous_radius : Continuous (radius : X → ℝ) :=
  continuous_fst.comp equiv.continuous

@[fun_prop] theorem contDiff_radius : ContDiff ℝ k (radius : X → ℝ) :=
  equiv.toContinuousLinearEquiv.contDiff.fst

variable {Z} [TopologicalSpace Z]
@[fun_prop] theorem continuous_point_of {f} {g : Z → Y}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun z ↦ (point (f z) (g z) : X)) :=
  by continuity
end RadialSplit

namespace RadialAlias
open RadialSplit
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RadialSplit X E]
  {a b : ℝ} [NormedAddCommGroup F] [NormedSpace ℝ F]
def RadiallySupported a b (f : X → F) :=
  support f ⊆ radius ⁻¹' Icc a b
variable (v : E) (f : X → F)
def slowDeriv z :=
  fderiv ℝ f z $ point 1 0
def directionalDeriv z :=
  fderiv ℝ f z $ point 0 v
variable {g : X → F} (hg : RadiallySupported a b g)
include hg
theorem radialSupport_fderiv_apply w :
    RadiallySupported a b (fderiv ℝ g · w) :=
  subset_tsupport _ |>.trans $ (tsupport_fderiv_apply_subset ℝ w).trans
    (closure_minimal hg $ isClosed_Icc.preimage continuous_radius)
end RadialAlias

section
variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

-- === NavierStokes.JetBounds ===
namespace JetBounds
open Finset Nat
variable {x : D} {n : ℕ}
/-- Differentiate a translation identity that holds near the evaluation point. -/
theorem fderiv_translate {f g : D → E} {v}
    (h : GermEq x (fun y ↦ f (y + v)) g) :
    fderiv ℝ f (x + v) = fderiv ℝ g x := by
  simpa only [fderiv_comp_add_right] using h.fderiv_eq (𝕜 := ℝ)

section
variable {f : E → F} (L : LinR D E)
theorem precomp_contraction_at (hL : ‖L‖ ≤ 1) (hf : SmAt f (L x)) :
    ‖jDeriv n (f ∘ L) x‖ ≤ ‖jDeriv n f (L x)‖ :=
  (linear_jet_bound_at L hf).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL))
theorem affine_contraction_at c (hL : ‖L‖ ≤ 1) (hf : SmAt f (L x + c)) :
    ‖jDeriv n (fun y ↦ f (L y + c)) x‖ ≤ ‖jDeriv n f (L x + c)‖ := by
  simpa only [comp_def, id_eq, iteratedFDeriv_comp_add_right] using
    precomp_contraction_at (n := n) L hL (hf.comp (L x) (contDiffAt_id.add contDiffAt_const))
end

theorem const_jet_le (a : E) : ‖jDeriv n (fun _ : D ↦ a) x‖ ≤ ‖a‖ := by
  cases n <;> simp [iteratedFDeriv_succ_const]

theorem add_jet_le {f g : D → E} (hf : SmAt f x) (hg : SmAt g x) :
    ‖jDeriv n (fun y ↦ f y + g y) x‖ ≤ ‖jDeriv n f x‖ + ‖jDeriv n g x‖ := by
  rw [jDeriv, fun_iteratedFDeriv_add_apply (hf.of_le (nat_le_infty n)) (hg.of_le (nat_le_infty n))]
  exact norm_add_le _ _

theorem prod_jet_le {f : D → E} {g : D → F} {C}
    (hf : SmAt f x) (hg : SmAt g x)
    (ha : ‖jDeriv n f x‖ ≤ C) (hb : ‖jDeriv n g x‖ ≤ C) :
    ‖jDeriv n (fun y ↦ (f y, g y)) x‖ ≤ C := by
  simpa only [iteratedFDeriv_prodMk (hf.of_le (nat_le_infty n))
    (hg.of_le (nat_le_infty n)) le_rfl, ContinuousMultilinearMap.opNorm_prod, max_le_iff] using And.intro ha hb

section

/-- A smooth function whose ambient jet vanishes at every order at the given point. -/
abbrev FlatAt (f : D → E) (x : D) := SmAt f x ∧ ∀ n, jDeriv n f x = 0

namespace FlatAt
variable {f : D → E} {x : D}
theorem of_germ (h : GermEq x f 0) : FlatAt f x :=
  ⟨contDiffAt_const.congr_of_eventuallyEq h, fun n ↦ by
    simpa only [Pi.zero_def, iteratedFDeriv_fun_zero]
      using (h.iteratedFDeriv ℝ n).eq_of_nhds⟩

theorem of_support_subset {K} (hf : Sm f) (hK : IsClosed K)
    (hs : support f ⊆ K) (hx : x ∉ interior K) : FlatAt f x :=
  ⟨hf.contDiffAt, fun n ↦ Function.notMem_support.mp <| fun h ↦ hx <|
    (hf.continuous_iteratedFDeriv (nat_le_infty n)).isOpen_support.subset_interior_iff.mpr
      ((support_iteratedFDeriv_subset n).trans (closure_minimal hs hK)) h⟩

theorem comp {g : F → D} {y} (hf : FlatAt f (g y)) (hg : SmAt g y) :
    FlatAt (f ∘ g) y := by
  refine ⟨hf.1.comp y hg, fun n ↦ ?_⟩
  rw [jDeriv, iteratedFDeriv_comp hf.1 hg (nat_le_infty n)]
  ext v
  simp [FormalMultilinearSeries.taylorComp, ftaylorSeries, hf.2]

theorem smul {a : D → ℝ} (ha : FlatAt a x) (hf : SmAt f x) :
    FlatAt (fun y ↦ a y • f y) x :=
  ⟨ha.1.smul hf, fun n ↦ by
    simpa [ha.2] using norm_iteratedFDeriv_bilinear_le_at
      (lsmul ℝ ℝ) ha.1 hf n⟩
end FlatAt
end
end JetBounds
/-- A carrier and a patch separate the ambient domain from the points at which
jets are estimated. Growth absorbs polynomial losses; scale records small parameters. -/
structure JetContext (ι D : Type*) where
  domain : ι → Set D
  patch : ι → Set D := fun _ ↦ univ
  growth : ι → D → ℝ := fun _ _ ↦ 1
  scale : ι → ℝ := fun _ ↦ 1
  growth_ge_one : ∀ i x, x ∈ domain i ∩ patch i → 1 ≤ growth i x := by intros; exact le_rfl
  scale_pos : ∀ i, 0 < scale i := by intros; exact zero_lt_one

namespace JetContext
variable {ι D : Type*}

section
variable (C : JetContext ι D)
def carrier (i : ι) := C.domain i ∩ C.patch i

theorem growth_nonneg {i x} (hx : x ∈ C.carrier i) :
    0 ≤ C.growth i x := zero_le_one.trans (C.growth_ge_one i x hx)

def on_patch (K : ι → Set D) :=
  { C with
    patch := fun i ↦ C.patch i ∩ K i
    growth_ge_one := fun i x hx ↦ C.growth_ge_one i x ⟨hx.1, hx.2.1⟩ }
end

def reindex {κ : Type*} (C : JetContext ι D) (a : κ → ι) : JetContext κ D :=
  ⟨C.domain ∘ a, C.patch ∘ a, C.growth ∘ a, C.scale ∘ a, fun i ↦ C.growth_ge_one (a i),
    fun i ↦ C.scale_pos (a i)⟩

def pullback {κ X : Type*} (C : JetContext ι D) (a : κ → ι) (φ : X → D) : JetContext κ X :=
  ⟨fun i ↦ φ ⁻¹' C.domain (a i), fun i ↦ φ ⁻¹' C.patch (a i),
   fun i x ↦ C.growth (a i) (φ x), C.scale ∘ a, fun i x ↦ C.growth_ge_one (a i) (φ x),
   fun i ↦ C.scale_pos (a i)⟩

def factor {ι D : Type*} (C : JetContext ι D) (w : ι → D → ℝ)
    (loss : Nseq) (m p : ℕ) (i : ι) (x : D) :=
  C.scale i ^ (-loss m) * C.growth i x ^ p * w i x

end JetContext

/-- A finite prefix of order estimates, uniform over a weighted carrier. -/
abbrev JetContext.PrefixBounds {ι D : Type*} (C : JetContext ι D)
    (w : ι → D → ℝ) (loss : Nseq) (jet : ℕ → ι → D → ℝ) : Prop :=
  ∀ m, ∃ A ≥ 0, ∃ p : ℕ, ∀ i, JetBounds.BoundPrefix m
    (jet · i) (C.carrier i) (fun x ↦ A * C.scale i ^ (-loss m) * C.growth i x ^ p * w i x)

/-- Uniform bounds at individual orders give a single bound for a finite prefix. -/
theorem JetContext.prefix {ι D : Type*} (C : JetContext ι D) (w : ι → D → ℝ) (loss : Nseq)
    {b : ℕ → ι → D → ℝ}
    (hscale : ∀ i, Monotone fun j ↦ C.scale i ^ (-loss j))
    (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x)
    (hb : ∀ j, ∃ A ≥ 0, ∃ p : ℕ, ∀ i x, x ∈ C.carrier i →
      b j i x ≤ A * C.scale i ^ (-loss j) * C.growth i x ^ p * w i x) :
    C.PrefixBounds w loss b := by
  intro m
  choose A hA p h using hb
  obtain ⟨⟨B,q⟩, hB, hp⟩ := JetBounds.finite_prefix_ub (fun j ↦ (A j, p j)) (0, 0) m
  refine ⟨B, hB.1, q, fun i x hx j hj ↦ (h j i x hx).trans ?_⟩
  have := C.growth_ge_one i x hx
  have := rpow_nonneg (C.scale_pos i).le (-loss j)
  have := rpow_nonneg (C.scale_pos i).le (-loss m)
  have := hscale i hj
  have := hB.1
  obtain ⟨_, _⟩ := hp j hj
  bound

theorem JetContext.profile_prefix {ι D E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {C : JetContext ι D} {u : E → F}
    (h : ∀ j, ∃ A, ∀ y, ‖jDeriv j u y‖ ≤ A) (φ : ι → D → E) :
    C.PrefixBounds 1 0 (fun j i x ↦ ‖jDeriv j u (φ i x)‖) :=
  C.prefix 1 0 (fun _ _ _ _ ↦ le_rfl) (by simp) fun j ↦
    let ⟨A, hA⟩ := h j
    ⟨max 0 A, le_max_left .., 0, fun i x _ ↦ by
      simp_all⟩

abbrev JetContext.band {D : Type*} (N : ℕ) (U : ℕ → Set D) (q L : Nseq)
    (hq : ∀ n, 0 < q n) (hL : ∀ n ≥ N, 1 ≤ L n) : JetContext ℕ D :=
  { domain := U, patch := fun n ↦ {_x | N ≤ n}, scale := q, growth := fun n _ ↦ L n
    scale_pos := hq, growth_ge_one := fun n _ hx ↦ hL n hx.2 }

/-- Uniform bounds on ambient derivatives of every order up to the cutoff. -/
structure WeightedJets {ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : JetContext ι D) (w : ι → D → ℝ) (loss : ℕ → ℝ) (f : ι → D → E) : Prop where
  weight_nonneg : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x
  smoothAt : ∀ i x, x ∈ C.carrier i → SmAt (f i) x
  bounds : C.PrefixBounds w loss (fun j i x ↦ ‖iteratedFDeriv ℝ j (f i) x‖)

/-- Jets whose rate is expressed as a gain rather than a loss. -/
abbrev JetContext.GainJets {ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : JetContext ι D) (gain : Nseq) (f : ι → D → E) :=
  WeightedJets C (fun _ _ ↦ 1) (-gain ·) f

namespace WeightedJets
variable {ι κ : Type*}
    {C C' : JetContext ι D} {w v : ι → D → ℝ} {loss loss' : ℕ → ℝ}
    {f g : ι → D → E} {u : ι → D → F}

theorem smooth_on (hf : WeightedJets C w loss f) i
    (hpatch : C.domain i ⊆ C.patch i := by exact fun _ _ ↦ trivial) :
    SmOn (f i) (C.domain i) :=
  fun _ hx ↦ (hf.smoothAt i _ ⟨hx, hpatch hx⟩).contDiffWithinAt

theorem bounds_one (hf : WeightedJets C w loss f) m :
    ∃ A ≥ 1, ∃ p, ∀ i x, x ∈ C.carrier i → ∀ j ≤ m,
      ‖jDeriv j (f i) x‖ ≤ A * C.scale i ^ (-loss m) * C.growth i x ^ p * w i x := by
  obtain ⟨A, hA, p, h⟩ := hf.bounds m
  refine ⟨max 1 A, le_max_left .., p, fun i x hx j hj ↦ (h i x hx j hj).trans ?_⟩
  have := C.growth_nonneg hx
  have := hf.weight_nonneg i x hx
  have := (C.scale_pos i).le
  bound

theorem of_order (hscale : ∀ i, C.scale i ≤ 1) (hloss : Monotone loss)
    (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x)
    (hs : ∀ i x, x ∈ C.carrier i → SmAt (f i) x)
    (hb : ∀ j, ∃ A ≥ 0, ∃ p : ℕ, ∀ i x, x ∈ C.carrier i →
      ‖jDeriv j (f i) x‖ ≤ A * C.scale i ^ (-loss j) * C.growth i x ^ p * w i x) :
    WeightedJets C w loss f :=
  ⟨hw, hs, C.prefix w loss
    (fun i _ _ h ↦ rpow_le_rpow_of_exponent_ge (C.scale_pos i) (hscale i) (neg_le_neg (hloss h))) hw hb⟩

/-- Sum a bounded number of germs on each fiber of a jet context. -/
theorem window_sum {w f}
    (hf : WeightedJets (C.reindex Prod.fst) (w ∘ Prod.fst) loss f)
    {g : ι → D → E} N (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x)
    (hcover : ∀ i x, x ∈ C.carrier i → ∃ J : Finset κ, J.card ≤ N ∧
      g i =ᶠ[𝓝 x] fun y ↦ ∑ l ∈ J, f (i,l) y) : WeightedJets C w loss g := by
  refine ⟨hw, fun i x hx ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨J, _, he⟩ := hcover i x hx
    exact (ContDiffAt.sum fun l _ ↦ hf.smoothAt (i,l) x hx).congr_of_eventuallyEq he
  · obtain ⟨A, hA, p, hb⟩ := hf.bounds m
    refine ⟨N * A, by positivity, p, fun i x hx j hj ↦ ?_⟩
    obtain ⟨J, hN, he⟩ := hcover i x hx
    dsimp only
    rw [(he.iteratedFDeriv ℝ j).self_of_nhds, iteratedFDeriv_fun_sum_apply
      (fun l _ ↦ (hf.smoothAt (i,l) x hx).of_le (nat_le_infty j))]
    refine (norm_sum_le_of_le J fun l _ ↦ hb (i,l) x hx j hj).trans ?_
    have := hw i x hx
    have := C.growth_nonneg hx
    have := (C.scale_pos i).le
    simp [JetContext.reindex, mul_assoc]
    gcongr

/-- Transfer jets between carriers by changing the majorant on a matching germ.
Points where every jet vanishes need no matching source. -/
theorem transfer {T} {v : κ → D → ℝ} {g : κ → D → E}
    {R : κ → D → ι → Prop} (hf : WeightedJets C w loss f)
    (hv : ∀ i x, x ∈ T.carrier i → 0 ≤ v i x)
    (hcover : ∀ i x, x ∈ T.carrier i →
      (∃ l, x ∈ C.carrier l ∧ R i x l ∧ GermEq x (g i) (f l)) ∨ JetBounds.FlatAt (g i) x)
    (h : ∀ m p, ∃ B ≥ 0, ∃ q : ℕ, ∀ i x, x ∈ T.carrier i → ∀ l, x ∈ C.carrier l →
      R i x l → C.factor w loss m p l x ≤ B * T.factor v loss' m q i x) :
    WeightedJets T v loss' g := by
  refine ⟨hv, fun i x hx ↦ ?_, fun m ↦ ?_⟩
  · rcases hcover i x hx with ⟨l, hl, _, he⟩ | he
    · exact (hf.smoothAt l x hl).congr_of_eventuallyEq he
    simp_all
  obtain ⟨A, hA, p, hb⟩ := hf.bounds m
  obtain ⟨B, hB, q, h⟩ := h m p
  refine ⟨A * B, mul_nonneg hA hB, q, fun i x hx j hj ↦ ?_⟩
  change ‖jDeriv j (g i) x‖ ≤ _
  rcases hcover i x hx with ⟨l, hl, hr, he⟩ | ⟨_, hz⟩
  · rw [jDeriv, (he.iteratedFDeriv ℝ j).eq_of_nhds]
    exact (hb l x hl j hj).trans (by simpa only [JetContext.factor, mul_assoc]
      using mul_le_mul_of_nonneg_left (h i x hx l hl hr) hA)
  · rw [hz, norm_zero]
    have := hv i x hx
    have := T.growth_nonneg hx
    have := (T.scale_pos i).le
    positivity

/-- Glue copy germs while retaining the band and label. -/
theorem of_copy_germs {I : Type*} {S : JetContext (ι × κ × I) D}
    {T : JetContext (ι × κ) D} {w v f} {g : ι × κ → D → E}
    (hf : WeightedJets S w loss f)
    (hw : ∀ i x, x ∈ T.carrier i → 0 ≤ v i x)
    (hcover : ∀ i x, x ∈ T.carrier i →
      (∃ k, x ∈ S.carrier (i.1,i.2,k) ∧ GermEq x (g i) (f (i.1,i.2,k))) ∨ GermEq x (g i) 0)
    (hfactor : ∀ m p i x, S.factor w loss m p i x = T.factor v loss m p (i.1,i.2.1) x := by
      intros
      rfl) : WeightedJets T v loss g :=
  hf.transfer (R := fun i _ l ↦ i = (l.1,l.2.1)) hw (fun i x hx ↦
    (hcover i x hx).imp (fun ⟨k, hk, he⟩ ↦ ⟨(i.1,i.2,k), hk, rfl, he⟩) JetBounds.FlatAt.of_germ)
    fun m p ↦ ⟨1, zero_le_one, p, by simp_all⟩

section
variable (hf : WeightedJets C w loss f)
include hf
theorem congr_germ 
    (he : ∀ i x, x ∈ C.carrier i → f i =ᶠ[𝓝 x] g i) : WeightedJets C w loss g :=
  hf.transfer hf.weight_nonneg
    (fun i x hx ↦ .inl ⟨i, hx, rfl, (he i x hx).symm⟩)
    fun _ p ↦ ⟨1, zero_le_one, p, by simp_all⟩

theorem congr_values 
    (he : ∀ i x, f i x = g i x) : WeightedJets C w loss g :=
  hf.congr_germ fun i _ _ ↦ Eventually.of_forall (he i)

theorem congr_on (hU : ∀ i, IsOpen (C.domain i))
    (he : ∀ i, EqOn (f i) (g i) (C.domain i)) : WeightedJets C w loss g :=
  hf.congr_germ fun i _ hx ↦ eventually_of_mem ((hU i).mem_nhds hx.1) (he i)
end

/-- Change the majorant on the old carrier and extend across points where all jets vanish. -/
theorem reweight_flat {T} (hf : WeightedJets C w loss f)
    (hw : ∀ i x, x ∈ T.carrier i → 0 ≤ v i x)
    (hcover : ∀ i x, x ∈ T.carrier i → x ∈ C.carrier i ∨
      JetBounds.FlatAt (f i) x)
    (h : ∀ m p, ∃ B ≥ 0, ∃ q : ℕ, ∀ i x, x ∈ T.carrier i → x ∈ C.carrier i →
      C.factor w loss m p i x ≤ B * T.factor v loss' m q i x) :
    WeightedJets T v loss' f :=
  hf.transfer hw (fun i x hx ↦
    (hcover i x hx).imp_left fun hi ↦ ⟨i, hi, rfl, EventuallyEq.rfl⟩) fun m p ↦
    let ⟨B, hB, q, h⟩ := h m p
    ⟨B, hB, q, fun i x hx l hi he ↦ by grind⟩

/-- Transport the outer jet bounds along a chart before applying the chain rule. -/
theorem pull_prefix {X}
    {T : JetContext κ X} {v : κ → X → ℝ} (hf : WeightedJets C w loss f)
    (a : κ → ι) (φ : κ → X → D)
    (hm : ∀ i x, x ∈ T.carrier i → φ i x ∈ C.carrier (a i))
    {B q}
    (hg : ∀ i x, x ∈ T.carrier i → C.growth (a i) (φ i x) ≤ B * T.growth i x ^ q)
    (hw : ∀ m i x, x ∈ T.carrier i →
      C.scale (a i) ^ (-loss m) * w (a i) (φ i x) ≤ T.scale i ^ (-loss' m) * v i x)
    (hB : 0 ≤ B) :
    T.PrefixBounds v loss' (fun j i x ↦ ‖jDeriv j (f (a i)) (φ i x)‖) := by
  intro m
  obtain ⟨K, hK, b, hb⟩ := hf.bounds m
  refine ⟨K * B ^ b, by positivity, q * b, fun i x hx j hj ↦ ?_⟩
  let y := φ i x
  have hy := hm i x hx
  have := T.growth_nonneg hx
  have := hf.weight_nonneg (a i) y hy
  have := (C.scale_pos (a i)).le
  calc
    _ ≤ (K * C.growth (a i) y ^ b) * (C.scale (a i) ^ (-loss m) * w (a i) y) :=
      by grind
    _ ≤ (K * (B * T.growth i x ^ q) ^ b) * (T.scale i ^ (-loss' m) * v i x) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (C.growth_nonneg hy) (hg i x hx) b) hK)
        (hw m i x hx) (by positivity) (by positivity)
    _ = _ := by ring

section
variable (hf : WeightedJets C w loss f)
include hf
theorem restrict_growth
    (hc : ∀ i, C'.carrier i ⊆ C.carrier i)
    (hG : ∀ i x, x ∈ C'.carrier i → C.growth i x ≤ C'.growth i x)
    (hS : ∀ m i, C.scale i ^ (-loss m) ≤ C'.scale i ^ (-loss m) := by simp) :
    WeightedJets C' w loss f :=
  ⟨fun i x hx ↦ hf.weight_nonneg i x (hc i hx), fun i x hx ↦ hf.smoothAt i x (hc i hx),
    hf.pull_prefix id (fun _ ↦ id) (fun i x hx ↦ hc i hx)
      (B := 1) (q := 1) (by simp_all)
      (fun m i x hx ↦ mul_le_mul_of_nonneg_right (hS m i) (hf.weight_nonneg i x (hc i hx)))
      zero_le_one⟩

theorem restrict
    (hsub : ∀ i, C'.carrier i ⊆ C.carrier i)
    (hS : C'.scale = C.scale) (hG : C'.growth = C.growth) :
    WeightedJets C' w loss f :=
  hf.restrict_growth hsub (by simp_all) (by simp_all)

/-- Change the scale and weight, allowing the comparison to be restricted to
the part of the carrier where the jet is nonzero. -/
theorem reweight_factor
    (hv : ∀ i x, x ∈ C.carrier i → 0 ≤ v i x)
    {B : ℝ} (hB : 0 ≤ B) (P : ι → D → Prop := fun _ _ ↦ True)
    (h : ∀ m i x, x ∈ C.carrier i → P i x →
      C.scale i ^ (-loss m) * w i x ≤ B * (C.scale i ^ (-loss' m) * v i x))
    (hz : ∀ i x, x ∈ C.carrier i → ¬ P i x → ∀ j, jDeriv j (f i) x = 0 := by simp) :
    WeightedJets C v loss' f := by
  classical
  refine hf.transfer (R := fun i x l ↦ l = i ∧ P i x) hv (fun i x hx ↦
    if hp : P i x then .inl ⟨i, hx, ⟨rfl, hp⟩, .rfl⟩
    else .inr ⟨hf.smoothAt i x hx, hz i x hx hp⟩)
    fun m p ↦ ⟨B, hB, p, fun i x hx l _ ⟨rfl, hp⟩ ↦ ?_⟩
  simpa [JetContext.factor, mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left (h m l x hx hp) (pow_nonneg (C.growth_nonneg hx) p)
theorem mono_weight 
    (h : ∀ i x, x ∈ C.carrier i → w i x ≤ v i x) : WeightedJets C v loss f :=
  hf.reweight_factor (fun i x hx ↦ (hf.weight_nonneg i x hx).trans (h i x hx)) zero_le_one (h := fun m i x hx _ ↦ by
    simpa only [one_mul] using mul_le_mul_of_nonneg_left (h i x hx) (rpow_nonneg (C.scale_pos i).le (-loss m)))

theorem mono_loss 
    (h1 : ∀ i, C.scale i ≤ 1)
    (h : ∀ m, loss m ≤ loss' m) : WeightedJets C w loss' f :=
  hf.reweight_factor hf.weight_nonneg zero_le_one (h := fun m i x hx _ ↦ by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_ge (C.scale_pos i) (h1 i) (neg_le_neg (h m)))
        (hf.weight_nonneg i x hx))

theorem on_patch K :
    WeightedJets (C.on_patch K) w loss f :=
  hf.restrict (fun _ _ hx ↦ ⟨hx.1, hx.2.1⟩) rfl rfl
end

theorem mono_gain {r R : Nseq} (hf : WeightedJets C w (-R ·) f)
    (hscale : ∀ i, C.scale i ≤ 1) (h : ∀ m, r m ≤ R m) : WeightedJets C w (-r ·) f :=
  hf.mono_loss hscale fun m ↦ neg_le_neg (h m)

theorem index_const {a : ι → E} (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x)
    {A} {p} (hA : 0 ≤ A)
    (ha : ∀ m i x, x ∈ C.carrier i → ‖a i‖ ≤ A * C.scale i ^ (-loss m) * C.growth i x ^ p * w i x) :
    WeightedJets C w loss (fun i _ ↦ a i) :=
  ⟨hw, fun _ _ _ ↦ contDiffAt_const, fun m ↦ ⟨A, hA, p, fun i x hx _ _ ↦
    (JetBounds.const_jet_le (a i)).trans (ha m i x hx)⟩⟩

theorem zero (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x) :
    WeightedJets C w loss (fun _ _ ↦ (0 : E)) :=
  index_const (p := 0) hw le_rfl (by simp)

theorem const_uniform (a : ι → E) {B} (ha : ∀ i, ‖a i‖ ≤ B) :
    WeightedJets C (fun _ _ ↦ 1) 0 (fun i _ ↦ a i) :=
  index_const (p := 0) (by simp) (le_max_right B 0)
    fun _ i _ _ ↦ by simp_all

theorem const_fixed (c : E) : WeightedJets C (fun _ _ ↦ 1) 0 (fun _ _ ↦ c) :=
  const_uniform (fun _ ↦ c) fun _ ↦ le_rfl

/-- A finite family of jet estimates shares one constant and one degree. -/
theorem stack_finite [Finite κ] {v : κ → ι → D → ℝ} {u : κ → ι → D → E}
    (h : ∀ k, WeightedJets C (v k) loss (u k)) :
    WeightedJets (C.reindex (Prod.fst : ι × κ → ι))
      (fun i ↦ v i.2 i.1) loss (fun i ↦ u i.2 i.1) := by
  refine ⟨fun i ↦ (h i.2).weight_nonneg i.1, fun i ↦ (h i.2).smoothAt i.1, fun m ↦ ?_⟩
  choose A hA p hb using fun k ↦ (h k).bounds m
  obtain ⟨⟨B,q⟩, hB, hp⟩ := JetBounds.finite_upper finite_univ (fun k ↦ (A k, p k)) (0, 0)
  refine ⟨B, hB.1, q, fun i x hx j hj ↦ (hb i.2 i.1 x hx j hj).trans ?_⟩
  have := (C.scale_pos i.1).le
  have := C.growth_ge_one i.1 x hx
  have := (h i.2).weight_nonneg i.1 x hx
  have := hB.1
  obtain ⟨_, _⟩ := hp i.2 trivial
  bound

theorem sum (K : Finset κ) {f : κ → ι → D → E}
    (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x)
    (hf : ∀ k ∈ K, WeightedJets C w loss (f k)) :
    WeightedJets C w loss (fun i x ↦ ∑ k ∈ K, f k i x) := by
  classical
  exact (stack_finite (κ := K) fun k ↦ hf k k.2).window_sum K.card hw fun i _ _ ↦
    ⟨Finset.univ, by simp, Eventually.of_forall fun x ↦ (Finset.sum_coe_sort K (fun k ↦ f k i x)).symm⟩

theorem add (hf : WeightedJets C w loss f) (hg : WeightedJets C w loss g) :
    WeightedJets C w loss (fun i x ↦ f i x + g i x) := by
  have h (b : Bool) : WeightedJets C w loss (b.rec g f) := by cases b <;> assumption
  simpa using sum Finset.univ hf.weight_nonneg fun b _ ↦ h b

theorem clm (hf : WeightedJets C w loss f) (L : LinR E F) :
    WeightedJets C w loss (fun i x ↦ L (f i x)) := by
  refine ⟨hf.weight_nonneg, fun i x hx ↦ L.contDiff.contDiffAt.comp x (hf.smoothAt i x hx), fun m ↦ ?_⟩
  obtain ⟨A, hA, p, hb⟩ := hf.bounds m
  exact ⟨‖L‖ * A, by positivity, p, fun i x hx j hj ↦
    (L.norm_iteratedFDeriv_comp_left (hf.smoothAt i x hx) (nat_le_infty j)).trans <| by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb i x hx j hj) (norm_nonneg L)⟩

theorem prodMk {g : ι → D → F} (hf : WeightedJets C w loss f) (hg : WeightedJets C w loss g) :
    WeightedJets C w loss (fun i x ↦ (f i x, g i x)) := by
  simpa using (hf.clm (inl ℝ E F)).add (hg.clm (inr ℝ E F))

theorem pi [Fintype κ] [Nonempty κ] {f : ι → D → κ → E}
    (hf : ∀ k, WeightedJets C w loss (fun i x ↦ f i x k)) :
    WeightedJets C w loss f := by
  classical
  let ins := single ℝ (fun _ : κ ↦ E)
  apply (WeightedJets.sum Finset.univ
    (hf (Classical.choice inferInstance)).weight_nonneg
    (fun k _ ↦ (hf k).clm (ins k))).congr_values
  aesop

theorem neg (hf : WeightedJets C w loss f) :
    WeightedJets C w loss (fun i x ↦ -f i x) :=
  hf.clm (-ContinuousLinearMap.id ℝ E)

theorem const_smul (hf : WeightedJets C w loss f) (c : ℝ) :
    WeightedJets C w loss (fun i x ↦ c • f i x) :=
  hf.clm (c • ContinuousLinearMap.id ℝ E)

section
variable (hf : WeightedJets C w loss f)
include hf
theorem sub (hg : WeightedJets C w loss g)
    : WeightedJets C w loss (fun i x ↦ f i x - g i x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem bilinear (hu : WeightedJets C v loss' u)
    (L : E →L[ℝ] F →L[ℝ] G) :
    WeightedJets C (fun i x ↦ w i x * v i x) (fun m ↦ loss m + loss' m)
      (fun i x ↦ L (f i x) (u i x)) := by
  refine ⟨fun i x hx ↦ mul_nonneg (hf.weight_nonneg i x hx) (hu.weight_nonneg i x hx),
    fun i x hx ↦ (L.contDiff.contDiffAt.comp x (hf.smoothAt i x hx)).clm_apply
      (hu.smoothAt i x hx), fun m ↦ ?_⟩
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hu.bounds m
  exact ⟨‖L‖ * 2 ^ m * A * B, by positivity, p + q, fun i x hx j hj ↦
    (JetBounds.bilinear_jet_bound_at L (hf.smoothAt i x hx) (hu.smoothAt i x hx) hj
      (ha i x hx) (hb i x hx)).trans_eq (by dsimp only
                                            rw [neg_add, rpow_add (C.scale_pos i), pow_add]
                                            ring)⟩
end

theorem bilinear_unit (hf : WeightedJets C 1 0 f)
    (hu : WeightedJets C w loss u) (L : E →L[ℝ] F →L[ℝ] G) :
    WeightedJets C w loss (fun i x ↦ L (f i x) (u i x)) := by
  simpa only [Pi.one_apply, one_mul, Pi.zero_apply, zero_add] using hf.bilinear hu L

theorem smul_unit {a : ι → D → ℝ} (ha : WeightedJets C 1 0 a)
    (hf : WeightedJets C w loss f) : WeightedJets C w loss (fun i x ↦ a i x • f i x) :=
  ha.bilinear_unit hf (lsmul ℝ ℝ)

theorem mul_unit {f g : ι → D → ℝ} (hf : WeightedJets C 1 0 f)
    (hg : WeightedJets C w loss g) : WeightedJets C w loss (fun i x ↦ f i x * g i x) :=
  hf.bilinear_unit hg (mul ℝ ℝ)

theorem pow {f : ι → D → ℝ} (hf : WeightedJets C (fun _ _ ↦ 1) 0 f) n :
    WeightedJets C (fun _ _ ↦ 1) 0 (fun i x ↦ f i x ^ n) :=
  n.rec (const_fixed 1) fun _ ih ↦ ih.mul_unit hf

theorem div_const {f : ι → D → ℝ} (hf : WeightedJets C w loss f) c :
    WeightedJets C w loss (fun i x ↦ f i x / c) := by
  simpa [div_eq_inv_mul] using hf.const_smul c⁻¹

section
variable (hf : WeightedJets C w loss f)
include hf
theorem index_smul (a : ι → ℝ) :
    WeightedJets C (fun i x ↦ ‖a i‖ * w i x) loss (fun i x ↦ a i • f i x) := by
  have ha : WeightedJets C (fun i _ ↦ ‖a i‖) 0 (fun i _ ↦ a i) :=
    index_const (p := 0) (fun _ _ _ ↦ norm_nonneg _) zero_le_one (by simp)
  simpa only [Pi.zero_apply, zero_add, lsmul_apply] using ha.bilinear hf (lsmul ℝ ℝ)

theorem fderiv :
    WeightedJets C w (fun m ↦ loss (m + 1)) (fun i ↦ _root_.fderiv ℝ (f i)) := by
  refine ⟨hf.weight_nonneg, fun i x hx ↦ (hf.smoothAt i x hx).fderiv_right (by simp), fun m ↦ ?_⟩
  obtain ⟨A, hA, p, hb⟩ := hf.bounds (m + 1)
  exact ⟨A, hA, p, fun i x hx j hj ↦ by
    dsimp only
    rw [norm_iteratedFDeriv_fderiv]
    simp_all⟩

theorem directional v :
    WeightedJets C w (fun m ↦ loss (m + 1))
      (fun i x ↦ _root_.fderiv ℝ (f i) x v) :=
  hf.fderiv.clm (apply ℝ E v)

theorem reindex (a : κ → ι) :
    WeightedJets (C.reindex a) (w ∘ a) loss (f ∘ a) :=
  ⟨fun i ↦ hf.weight_nonneg (a i), fun i ↦ hf.smoothAt (a i), fun m ↦
    let ⟨A, hA, p, hb⟩ := hf.bounds m
    ⟨A, hA, p, fun i ↦ hb (a i)⟩⟩
end

theorem fderiv_prodMk {u : ι → D → E} {v : ι → D → F}
    (hu : WeightedJets C w loss (fun i ↦ _root_.fderiv ℝ (u i)))
    (hv : WeightedJets C w loss (fun i ↦ _root_.fderiv ℝ (v i)))
    (hs : ∀ i x, x ∈ C.carrier i → SmAt (fun y ↦ (u i y, v i y)) x) :
    WeightedJets C w loss (fun i ↦ _root_.fderiv ℝ (fun y ↦ (u i y, v i y))) :=
  ((hu.prodMk hv).clm (prodₗᵢ ℝ).toContinuousLinearEquiv.toContinuousLinearMap).congr_germ
    fun i x hx ↦ (((hs i x hx).of_le (nat_le_infty 1)).eventually nofun).mono
      fun _ h ↦ ((h.fst.differentiableAt one_ne_zero).fderiv_prodMk
        (h.snd.differentiableAt one_ne_zero)).symm

/-- Only the derivatives of the inner chart enter the chain rule bound. -/
theorem comp_fderiv {δ : Nseq} {φ : ι → D → F} {u : ι → F → E}
    (hf : WeightedJets C 1 δ (fun i ↦ _root_.fderiv ℝ (φ i)))
    (hs : ∀ i x, x ∈ C.carrier i → SmAt (φ i) x)
    (hu : ∀ i x, x ∈ C.carrier i → SmAt (u i) (φ i x))
    (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x)
    (ho : C.PrefixBounds w loss (fun j i x ↦ ‖jDeriv j (u i) (φ i x)‖))
    (hr : ∀ m i x, x ∈ C.carrier i → 1 ≤ C.scale i ^ (-δ m) := by simp) :
    WeightedJets C w (fun m ↦ loss m + δ m * m) (fun i x ↦ u i (φ i x)) := by
  refine ⟨hw, fun i x hx ↦ (hu i x hx).comp x (hs i x hx), fun m ↦ ?_⟩
  obtain ⟨A, hA, p, ha⟩ := ho m
  obtain ⟨B, hB, q, hb⟩ := hf.bounds_one m
  refine ⟨m.factorial * A * B ^ m, by positivity, p + q * m, fun i x hx j hj ↦ ?_⟩
  refine (JetBounds.comp_prefix_bound_at (hs i x hx) (hu i x hx)
    ((norm_nonneg _).trans (ha i x hx 0 (Nat.zero_le _))) (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hB (hr m i x hx))
    (one_le_pow₀ (C.growth_ge_one i x hx) (n := q))) (ha i x hx) ?_ hj).trans_eq ?_
  · intro k hk hkm
    cases k with
    | zero => omega
    | succ n =>
      simpa only [norm_iteratedFDeriv_fderiv, Pi.one_apply, mul_one] using hb i x hx n (Nat.le_of_succ_le hkm)
  dsimp only
  rw [neg_add, rpow_add (C.scale_pos i), ← neg_mul, rpow_mul_natCast (C.scale_pos i).le,
    mul_pow, mul_pow, ← pow_mul, pow_add]
  ring

/-- Affine charts use the chain rule with a constant derivative family. -/
theorem comp_affine {u : ι → F → E} (L : ι → LinR D F) (c : ι → F)
    (hu : ∀ i x, x ∈ C.carrier i → SmAt (u i) (L i x + c i))
    (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x)
    (hb : C.PrefixBounds w loss (fun j i x ↦ ‖jDeriv j (u i) (L i x + c i)‖))
    {A p} (hA : 0 ≤ A)
    (hL : ∀ i x, x ∈ C.carrier i → ‖L i‖ ≤ A * C.growth i x ^ p) :
    WeightedJets C w loss (fun i x ↦ u i (L i x + c i)) := by
  have hD := index_const (C := C) (w := 1) (loss := 0) (a := L) (p := p)
    (by simp) hA (by simp_all)
  simpa using (hD.congr_values fun i x ↦ ((L i).hasFDerivAt.add_const (c i)).fderiv.symm).comp_fderiv
    (fun _ _ _ ↦ by unfold SmAt; fun_prop) hu hw hb

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
/-- Pull back along a chart with a controlled linear part, allowing new weights and scales. -/
theorem precomp_affine
    {T : JetContext κ X} {v} (hf : WeightedJets C w loss f)
    (a : κ → ι) (L : κ → LinR X D) {φ : κ → X → D}
    (hφ : ∀ i x, φ i x = L i x + φ i 0)
    (hm : ∀ i x, x ∈ T.carrier i → φ i x ∈ C.carrier (a i))
    {A B p q} (hA : 1 ≤ A) (hB : 1 ≤ B)
    (hL : ∀ i x, x ∈ T.carrier i → ‖L i‖ ≤ A * T.growth i x ^ p)
    (hg : ∀ i x, x ∈ T.carrier i → C.growth (a i) (φ i x) ≤ B * T.growth i x ^ q)
    (hw : ∀ m i x, x ∈ T.carrier i →
      C.scale (a i) ^ (-loss m) * w (a i) (φ i x) ≤ T.scale i ^ (-loss' m) * v i x) :
    WeightedJets T v loss' (fun i x ↦ f (a i) (φ i x)) := by
  let c i := φ i 0
  rw [funext fun i ↦ funext (hφ i)] at hm hg hw ⊢
  exact comp_affine L c (fun i x hx ↦ hf.smoothAt (a i) _ (hm i x hx))
    (fun i x hx ↦ nonneg_of_mul_nonneg_right
      ((mul_nonneg (rpow_nonneg (C.scale_pos (a i)).le _) (hf.weight_nonneg _ _ (hm i x hx))).trans
        (hw 0 i x hx)) (rpow_pos_of_pos (T.scale_pos i) _))
    (hf.pull_prefix a _ hm hg hw (zero_le_one.trans hB)) (zero_le_one.trans hA) hL

theorem precomp_linear
    (hf : WeightedJets C w loss f) (L : LinR X D) :
    WeightedJets (C.pullback id L) (fun i x ↦ w i (L x)) loss (fun i x ↦ f i (L x)) := hf.precomp_affine (p := 0) (q := 1) id (fun _ ↦ L) (fun _ _ ↦ by simp)
    (fun _ _ hx ↦ hx)
    (le_max_left 1 ‖L‖) le_rfl
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by aesop) (fun _ _ _ _ ↦ le_rfl)

end
/-- Apply a globally controlled profile in any family of affine charts. -/
theorem affine_profile {u : F → E} (hf : Sm u)
    (hb : ∀ j, ∃ A, ∀ y, ‖jDeriv j u y‖ ≤ A)
    (L : ι → LinR D F) (c : ι → F)
    {B} {p : ℕ} (hB : 1 ≤ B)
    (hL : ∀ i x, x ∈ C.carrier i → ‖L i‖ ≤ B * C.growth i x ^ p) :
    WeightedJets C (fun _ _ ↦ 1) 0 (fun i x ↦ u (L i x + c i)) :=
  comp_affine L c (fun _ _ _ ↦ hf.contDiffAt) (fun _ _ _ ↦ zero_le_one)
    (C.profile_prefix hb _) (zero_le_one.trans hB) hL

section
variable {φ : ι → D → F}
theorem comp {u : ι → F → E}
    (hf : WeightedJets C 1 0 φ)
    (hu : ∀ i x, x ∈ C.carrier i → SmAt (u i) (φ i x))
    (hw : ∀ i x, x ∈ C.carrier i → 0 ≤ w i x)
    (ho : C.PrefixBounds w loss (fun j i x ↦ ‖jDeriv j (u i) (φ i x)‖)) :
    WeightedJets C w loss (fun i x ↦ u i (φ i x)) := by
  simpa only [Pi.zero_apply, zero_mul, add_zero] using
    hf.fderiv.comp_fderiv hf.smoothAt hu hw ho (by simp)

/-- Compose without a scale loss, keeping the outer weight along the image. -/
theorem comp_pullback {T} {v : κ → F → ℝ} {u : κ → F → E}
    (hφ : WeightedJets C 1 0 φ) (hu : WeightedJets T v 0 u)
    (a : ι → κ) (hm : ∀ i x, x ∈ C.carrier i → φ i x ∈ T.carrier (a i))
    (hG : ∀ i x, x ∈ C.carrier i → T.growth (a i) (φ i x) ≤ C.growth i x) :
    WeightedJets C (fun i x ↦ v (a i) (φ i x)) 0 (fun i x ↦ u (a i) (φ i x)) :=
  hφ.comp (fun i x hx ↦ hu.smoothAt (a i) _ (hm i x hx))
    (fun i x hx ↦ hu.weight_nonneg (a i) _ (hm i x hx))
    (hu.pull_prefix a φ hm (q := 1) (by simp_all)
      (by simp) zero_le_one)

end

end WeightedJets

/-- Uniformly bounded jets, with no polynomial growth or scale loss. -/
abbrev UniformlyBoundedJets {ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (U : ι → Set D) (f : ι → D → E) :=
  WeightedJets { domain := U } (fun _ _ ↦ 1) 0 f

/-- The open carrier case with no order-dependent loss. -/
abbrev JetContext.unpatched {ι D : Type*} (U : ι → Set D) (G : ι → D → ℝ)
    (hG : ∀ i x, x ∈ U i → 1 ≤ G i x) : JetContext ι D :=
  { domain := U, growth := G, growth_ge_one := fun i x hx ↦ hG i x hx.1 }

namespace UniformlyBoundedJets
variable {ι : Type*} {U : ι → Set D} {f : ι → D → E}

/-- A finite family of smooth functions has uniformly bounded jets on a common compact set. -/
theorem of_compact [Finite ι] {K V} (hV : IsOpen V) (hf : ∀ i, SmOn (f i) V)
    (hK : IsCompact K) (hKV : K ⊆ V) : UniformlyBoundedJets (fun _ ↦ K) f := by
  have h i : UniformlyBoundedJets (fun _ : Unit ↦ K) (fun _ ↦ f i) :=
    ⟨by simp, fun _ _ hx ↦ (hf i).contDiffAt (hV.mem_nhds (hKV hx.1)), fun m ↦
      let ⟨B, hB, hb⟩ := JetBounds.compact_jet_bound hV (hf i) hK hKV m
      ⟨B, zero_le_one.trans hB, 0, fun _ x hx j hj ↦ by simpa using hb x hx.1 j hj⟩⟩
  exact (WeightedJets.stack_finite h).reindex fun i ↦ ((), i)

theorem bound (h : UniformlyBoundedJets U f) m :
    ∃ B ≥ 1, ∀ i, JetBounds.FiniteJetBound m (f i) (U i) B :=
  let ⟨A, hA, _, hb⟩ := h.bounds_one m
  ⟨A, hA, fun i x hx j hj ↦ by simpa using hb i x ⟨hx, trivial⟩ j hj⟩

theorem pull {κ X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : JetContext κ X} (h : UniformlyBoundedJets U f)
    (a : κ → ι) (L : LinR X D) (hm : ∀ i x, x ∈ C.carrier i → L x ∈ U (a i)) :
    WeightedJets C (fun _ _ ↦ 1) 0 (fun i x ↦ f (a i) (L x)) :=
  ((h.precomp_linear L).reindex a).restrict_growth
    (fun i x hx ↦ ⟨hm i x hx, trivial⟩) C.growth_ge_one

theorem of_bounded [ProperSpace D] {g : D → E} (hg : Sm g)
    {M} (h : ∀ i x, x ∈ U i → ‖x‖ ≤ M) : UniformlyBoundedJets U (fun _ ↦ g) :=
  (of_compact isOpen_univ (fun _ : Unit ↦ hg.contDiffOn)
    (isCompact_closedBall 0 M) (subset_univ _)).pull (fun _ ↦ ()) (.id ℝ _)
    (fun i x hx ↦ mem_closedBall_zero_iff.2 $ h i x hx.1)

theorem _root_.NavierStokes.WeightedJets.compact_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : JetContext ι D} {g : E → F} {V K}
    (hf : WeightedJets C 1 0 f) (hV : IsOpen V) (hg : SmOn g V)
    (hK : IsCompact K) (hKV : K ⊆ V) (hm : ∀ i x, x ∈ C.carrier i → f i x ∈ K) :
    WeightedJets C 1 0 (fun i x ↦ g (f i x)) :=
  hf.comp_pullback (of_compact hV (fun _ : Unit ↦ hg) hK hKV)
    (fun _ ↦ ()) (fun i _ hx ↦ ⟨hm i _ hx, trivial⟩) (fun _ _ ↦ C.growth_ge_one _ _)

theorem fderiv_linear (L : LinR D E) :
    UniformlyBoundedJets U (fun _ ↦ fderiv ℝ L) :=
  (WeightedJets.const_fixed L).congr_values fun _ _ ↦ L.fderiv.symm

end UniformlyBoundedJets

namespace PhaseJetBounds
export JetBounds (compact_jet_bound)
end PhaseJetBounds
