import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.DiskDivision

noncomputable section
open Metric Set
open scoped ComplexConjugate
namespace JointExpansions.AN15

abbrev FoldTriple (r : ℝ) := ℂ × ℂ × DiskAlg r

def FoldEquation {r : ℝ} (K : ℂ × ℂ → ℂ) (s : ℂ) (x : FoldTriple r) : Prop :=
  ∀ z : Disk r, let h := x.2.2.val z
    x.1 - x.2.1*z.val + z.val^2*h = K (z.val,s) + x.2.1*h - z.val*h^2 - h^3/3

def FoldIterationSpec : Prop :=
  ∀ {r : ℝ}, 0 < r → ∀ K : ℂ × ℂ → ℂ,
    (∀ z : Disk r, AnalyticAt ℂ K (z.val,0)) →
    (∀ z : Disk r, K (z.val,0) = 0) →
    ∀ b : ℝ, 0 < b →
    ∃ ε δ : ℝ, 0 < ε ∧ ε < b ∧ 0 < δ ∧
    ∃ X : ℂ → FoldTriple r, X 0 = 0 ∧
      DifferentiableOn ℂ X (ball 0 δ) ∧
      DifferentiableOn ℂ (fun p : ℂ × ℂ => extendDisk (X p.2).2.2.val p.1)
        (ball 0 r ×ˢ ball 0 δ) ∧
      ∀ s ∈ ball (0 : ℂ) δ, ‖X s‖ < ε ∧ FoldEquation K s (X s) ∧
        (∀ y : FoldTriple r, ‖y‖ ≤ ε → FoldEquation K s y → y = X s) ∧
        ((∀ z ∈ closedBall (0 : ℂ) r, K (conj z,conj s) = conj (K (z,s))) →
          (X (conj s)).1 = conj (X s).1 ∧ (X (conj s)).2.1 = conj (X s).2.1 ∧
          ∀ z ∈ closedBall (0 : ℂ) r,
            extendDisk (X (conj s)).2.2.val (conj z) = conj (extendDisk (X s).2.2.val z)) ∧
        ((∀ z ∈ closedBall (0 : ℂ) r, K (-z,s) = -K (z,s)) →
          (X s).1 = 0 ∧ ∀ z ∈ closedBall (0 : ℂ) r,
            extendDisk (X s).2.2.val (-z) = -extendDisk (X s).2.2.val z)
end JointExpansions.AN15
