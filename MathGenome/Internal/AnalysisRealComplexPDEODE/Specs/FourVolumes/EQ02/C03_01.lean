import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
open Set Filter
open scoped Topology Matrix.Norms.Operator
namespace FourVolumes.EQ02.FirstVariation
universe u v
variable {P : Type u} {E : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}

def product (M : P →L[ℝ] E →L[ℝ] E) (A : C(Icc a b, P)) (Y : C(Icc a b, E)) :
    C(Icc a b, E) :=
  ⟨fun t => M (A t) (Y t), (M.continuous.comp A.continuous).clm_apply Y.continuous⟩

def Solves (M : P →L[ℝ] E →L[ℝ] E) (A : C(Icc a b, P)) (B : C(Icc a b, E))
    (s : Icc a b) (ξ : E) (Y : C(Icc a b, E)) : Prop :=
  Y s = ξ ∧ ∃ y : ℝ → E, (∀ t : Icc a b, y t = Y t) ∧
    ∀ t : Icc a b, HasDerivWithinAt y ((product M A Y + B) t) (Icc a b) t

def Result (M : P →L[ℝ] E →L[ℝ] E) : Prop :=
  ∀ (a b : ℝ) (A : C(Icc a b, P)) (B : C(Icc a b, E)) (s : Icc a b) (ξ : E),
    (∃! Y, Solves M A B s ξ Y) ∧
    ∀ Y, Solves M A B s ξ Y →
      (∀ D F r η Z, Solves M D F r η Z →
        ‖Z - Y‖ ≤ Real.exp ((b-a) * ‖D‖) *
          (‖η - Y r‖ + (b-a) * ‖product M (D-A) Y + (F-B)‖)) ∧
      ∀ (D : ℕ → C(Icc a b, P)) (F Z : ℕ → C(Icc a b, E)) (r : ℕ → Icc a b) (η : ℕ → E),
        (∀ i, Solves M (D i) (F i) (r i) (η i) (Z i)) →
        Tendsto D atTop (𝓝 A) → Tendsto F atTop (𝓝 B) →
        Tendsto r atTop (𝓝 s) → Tendsto η atTop (𝓝 ξ) →
        Tendsto Z atTop (𝓝 Y) ∧
        Tendsto (fun i => product M (D i) (Z i) + F i) atTop (𝓝 (product M A Y + B))

def leftMul (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
    Matrix (Fin n) (Fin m) ℝ →L[ℝ] Matrix (Fin n) (Fin m) ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun A X => A * X) Matrix.add_mul
      (fun c A X => Matrix.smul_mul c A X) Matrix.mul_add
      (fun c A X => Matrix.mul_smul A c X)) 1
    (by intro A X; simpa using Matrix.linfty_opNorm_mul A X)

def matrices : Prop := ∀ n m, Result (leftMul n m)

def operators : Prop :=
  ∀ {U : Type u} {V : Type v} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V],
    Result (ContinuousLinearMap.compL ℝ U V V)

end FourVolumes.EQ02.FirstVariation
