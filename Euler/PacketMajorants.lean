import Euler.PacketGrades
import PDE.Sobolev.ParameterSobolev

/-!
# Packet majorants

Coarse majorants and tail bases controlling the surviving finite packet grades.
-/

open scoped RealInnerProductSpace
open ContDiff ContinuousLinearMap EulerCoerciveProjection EulerJetProductBounds EulerTimeH1OperatorProduct EulerTimeLp Finset Nat Polynomial Real

variable {E F G P ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]
noncomputable section
open EulerGevrey
open EulerOperatorGevreyCalculus

-- Merged_PacketMajorantShift

-- Merged_PacketCoarseMajorant
namespace EulerPacketCoarseMajorant

/-! A polynomial base controls every surviving finite packet grade after the final factorial split. -/

/-- Its N-degree is 220, leaving room in the source's exponent 300 for finite sums. -/
def gradeBase (R : ℝ) (N : ℕ) := (4*R*(550*N)^2)^110

-- Merged_PacketTailBase

variable (R H C : ℝ)
def tailBase (N : ℕ) :=
  (1+C*(1+18*↑(N+2)^2))*H^2*gradeBase R N

def tailPolynomialConstant :=
  (1+163*C)*H^2*(4*R*550^2)^110

variable (hC : 0 ≤ C) (N)
include hC
theorem tailBase_nonneg :
    0 ≤ tailBase R H C N := by
  unfold tailBase gradeBase
  positivity

theorem tailBase_absorption  n :
    (1+18*↑(N+2)^2)*C*H^(2*n+2)*gradeBase R N^(n+1) ≤
      tailBase R H C N^(n+1) := by
  simp [← mul_add_one, pow_mul, tailBase, mul_pow]
  unfold gradeBase
  gcongr
  grw [← le_self_pow₀ (by nlinarith) n.add_one_ne_zero]
  linarith

end EulerPacketCoarseMajorant
