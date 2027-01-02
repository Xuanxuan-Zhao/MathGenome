import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCharacter

noncomputable section
namespace IndexGeometry.TOP08.LensUnit
open KTheoryFoundations
open scoped MonoidAlgebra
universe u

def zeta := Complex.exp (2 * Real.pi * Complex.I / 5)

def polynomial {R : Type*} [Ring R] (x : R) : R :=
  (1+x)^4 - 3*(1+x+x^2+x^3+x^4)

def result : Prop :=
  ∀ {G : Type u} [Group G] (t : G), Nat.card G = 5 →
    (∀ g, g ∈ Subgroup.zpowers t) →
    let x : ℤ[G] := MonoidAlgebra.single t 1
    ∃ (M : Matrix (Fin 5) (Fin 5) ℤ) (a : (ℤ[G])ˣ)
      (f : ℤ[G] →+* ℂ) (χ : WhiteheadGroup G →* {r : ℝ // 0 < r}),
      (∀ i : Fin 5, x ^ i.val * polynomial x =
        ∑ j : Fin 5, M i j • x ^ j.val) ∧
      M.det = 1 ∧ a.val = polynomial x ∧ f x = zeta ∧
      (∀ {n : ℕ} (A : FiniteGL ℤ[G] n),
        (χ (Wh.ofStable (StableGL.ofFinite n A)).toMul).val = ‖(A.val.map f).det‖) ∧
      (χ (Wh.ofStable (StableGL.ofUnit ℤ[G] a)).toMul).val = ‖1 + zeta‖ ^ 4 ∧
      1 < ‖1 + zeta‖ ^ 4 ∧ Wh.ofStable (StableGL.ofUnit ℤ[G] a) ≠ 0
end IndexGeometry.TOP08.LensUnit
