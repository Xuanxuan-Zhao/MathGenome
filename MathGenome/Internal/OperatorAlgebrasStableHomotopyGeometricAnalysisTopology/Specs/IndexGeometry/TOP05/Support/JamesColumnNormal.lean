import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.JamesColumnGeometry

noncomputable section
open CategoryTheory Opposite
namespace IndexGeometry.TOP05.JamesBonds.Charts.Relative
open OrdinarySpec
variable {n k : ℕ} (b : Shape n k)

abbrev modelDegree (_ : Shape n k) : ℤ := 2 * (n : ℤ) - k
abbrev modelDual (G : Type) [AddCommGroup G] := (contra G).obj (op (modelChains b))

/-- Evaluation on one integral cycle, chosen independently of the coefficients. -/
def UniversalEvaluation (z : (modelChains b).cycles (modelDegree b)) : Prop :=
  ∀ (G : Type) [AddCommGroup G], ∃ e : modelH b G (modelDegree b) ≃+ G,
    ∀ a : (modelDual b G).cycles (modelDegree b),
      e ((modelDual b G).homologyπ _ a) =
        (show (modelChains b).X (modelDegree b) →ₗ[ℤ] G from
          (modelDual b G).iCycles _ a) ((modelChains b).iCycles _ z)

def modelVanishSpec : Prop :=
  ∀ {n k : ℕ}, 0 < n → ∀ (b : Shape n k) (G : Type) [AddCommGroup G] (i : ℤ),
    i ≠ modelDegree b → Subsingleton (modelH b G i)

def modelGeneratorSpec : Prop :=
  ∀ {n k : ℕ}, 0 < n → ∀ b : Shape n k,
    ∃ z : (modelChains b).cycles (modelDegree b), UniversalEvaluation b z

end IndexGeometry.TOP05.JamesBonds.Charts.Relative
