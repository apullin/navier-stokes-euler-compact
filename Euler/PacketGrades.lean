import Euler.PacketDynamics
import PDE.FourierElliptic.PressureInverse
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Finite packet grades

Truncations and finite grade supports of packet coefficient sequences, the grade convolution
algebra, and the residual grades of a finite packet.
-/

noncomputable section
open scoped ContDiff RealInnerProductSpace
open Finset

section
variable {E Q V W X ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V] [MeasurableSpace X]

open EulerSmoothLimit EulerVectorCalculus InnerProductSpace Topology

-- Merged_FiniteGradeSupport
namespace EulerFiniteGrades

variable (M : ℕ) (κ) {V : Type*} [AddCommGroup V]
def truncate (u : ℕ → V) n := if n ≤ M then u n else 0
section
variable (M n : ℕ) (u : ℕ → V)
@[simp] theorem truncate_of_le (hn : n ≤ M) :
    truncate M u n = u n := ite_eq_left hn

@[simp] theorem truncate_of_gt (hn : M < n) :
    truncate M u n = 0 := ite_eq_right hn.not_ge
end
def shiftDown M (u : ℕ → V) n := truncate M u $ n+1
def shiftUp (M : ℕ) (u : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => truncate M u n

def assemble (u c : ℕ → V) n :=
  truncate M u n + shiftUp M c n

theorem assemble_zero M {u c : ℕ → V} (hu : u 0=0) :
    assemble M u c 0 = 0 := by
  simp_all [assemble, shiftUp]

theorem assemble_interior M n (hn : 1 ≤ n) (hMn : n ≤ M) (u c : ℕ → V) :
    assemble M u c n = u n+c (n-1) := by
  grind [assemble, shiftUp.eq_def, truncate]

variable [Module ℝ V] [AddCommGroup W] [Module ℝ W] [AddCommGroup Q] [Module ℝ Q]
def evaluate (κ : ℝ) (u : ℕ → V) :=
  ∑ n ∈ range (M+1), κ^n • u n

def convolution (B : LinMap V (LinMap W Q)) (u : ℕ → V) (v : ℕ → W) n :=
  ∑ i ∈ range (M+1), ∑ j ∈ range (M+1), if i+j=n then B (u i) $ v j else 0

theorem evaluate_add (u v : ℕ → V) :
    evaluate M κ (fun n ↦ u n+v n) = evaluate M κ u+evaluate M κ v := by
  simp [evaluate, sum_add_distrib]

theorem map_evaluate (L : LinMap V W) u :
    L (evaluate M κ u) = evaluate M κ (L $ u ·) := by
  simp [evaluate]

theorem convolution_eq_range M n (hn : n ≤ M) (B : LinMap V (LinMap W Q)) u v :
    convolution M B u v n = ∑ i ∈ range (n+1), B (u i) (v $ n-i) := by
  rw [← Nat.sum_antidiagonal_eq_sum_range_succ fun i j ↦ B _ $ v j, convolution, ← sum_product', ← sum_filter]
  congr 1
  ext
  simp
  omega

theorem convolution_strict_congr M p (hp : 0 < p) (hMp : p ≤ M)
    {B : LinMap V (LinMap V W)} u u' (hu0 : u 0=0)
    (hu : ∀ i < p, u' i=u i) :
    convolution M B u' u' p = convolution M B u u p := by
  grind [convolution_eq_range, LinearMap.zero_apply]

/-- The fast grade p has exactly two possible dependencies on the new grade p. -/
theorem convolution_next_delta M p (hp : 2 ≤ p) (hMp : p+1 ≤ M)
    {B : LinMap V (LinMap V W)} u u' δ (hu0 : u 0=0)
    (hu : ∀ i < p, u' i=u i) (hd : u' p=u p+δ) :
    convolution M B u' u' (p+1) = convolution M B u u (p+1) +
      B δ (u 1) + B (u 1) δ := by
  have hterm i :
      B (u' i) (u' $ p+1-i) = B (u i) (u $ p+1-i) +
        (if i=p then B δ $ u 1 else 0) + if i=1 then B (u 1) δ else 0 := by
    grind [LinearMap.zero_apply, LinearMap.add_apply]
  simp [convolution_eq_range M _ hMp, hterm, sum_add_distrib]

theorem evaluate_truncate_extend M N (hMN : M ≤ N)  κ (u : ℕ → V) :
    evaluate N κ (truncate M u) = evaluate M κ u := by
  simp (disch := grind) [evaluate, ← sum_range_add_sum_Ico _ $ add_le_add_left hMN 1]

theorem evaluate_assemble (u c : ℕ → V) :
    evaluate (M+1) κ (assemble M u c) = evaluate M κ u + κ • evaluate M κ c := by
  unfold assemble
  rw [evaluate_add, evaluate_truncate_extend M _ $ by omega, add_right_inj, evaluate, sum_range_succ']
  simp (disch := grind) [evaluate, shiftUp, smul_sum, smul_smul, pow_succ']

end EulerFiniteGrades

-- Merged_PacketResidualGrades
namespace EulerPacketResidual

/-!
Exact grade expansion of a finite packet's momentum residual. The operators
may be instantiated by the actual value/derivative jets at each space-time
point; this file proves the finite algebra and does not assume an Euler solve.
-/

open EulerFiniteGrades

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Q] [Module ℝ Q] [AddCommGroup W] [Module ℝ W]

def coefficient M (L : LinMap V W) (G H : LinMap Q W)
    (B C : LinMap V (LinMap V W)) (u : ℕ → V) (p : ℕ → Q) n :=
  truncate M (L $ u ·) n + truncate M (G $ p ·) n +
    shiftDown M (H $ p ·) n + convolution M B u u n +
    shiftDown (2*M) (convolution M C u u) n

end EulerPacketResidual
end
