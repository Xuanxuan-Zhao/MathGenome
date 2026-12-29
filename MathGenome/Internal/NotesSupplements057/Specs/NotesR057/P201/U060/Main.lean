import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Resolution
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletResolvent
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.DirichletEigenbasis

open P201 P201.Elliptic P201.DirichletResolvent MeasureTheory
open P201Specs.Dirichlet P201Specs.DirichletEigenbasis
open scoped ENNReal Matrix.Norms.Elementwise
open Specs.NotesR057.P201.U059
namespace Specs.NotesR057.P201.U060

/-- R057-P2-01-060. The real resolution supplies a common enumeration for
every complex realization. Index zero denotes the first eigenvalue. -/
def dirichlet_eigenbasisC : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m + 1)), IsBoundedLipschitzOpen Ω →
    (Ω : Set (Space (m + 1))).Nonempty →
    ∀ (A : MatrixField (m + 1)) (hA : MemLp A ∞ (domainMeasure Ω))
      (κ : ℝ), 0 < κ → Elliptic Ω A κ → Symmetric Ω A →
    (∃ a : DenseForm ℂ (Hℂ Ω), IsCoefficientFormC Ω A a) ∧
    ∃ (b : HilbertBasis ℕ ℝ (Hℝ Ω)) (ev : ℕ → ℝ) (w : ℕ → Vℝ Ω),
      OperatorData Ω (coefficientForm Ω A hA) b ev w ∧ FormData Ω A b ev w ∧
      ∀ a : DenseForm ℂ (Hℂ Ω), IsCoefficientFormC Ω A a →
        ∃ (e : HilbertBasis ℕ ℂ (Hℂ Ω)) (v : ℕ → Vℂ Ω),
          (∀ i, e i = ofRealH Ω (b i)) ∧ (∀ i, v i = ofRealV Ω (w i)) ∧
          OperatorDataC Ω a e ev v ∧ FormDataC Ω A e ev v ∧
          ∀ r : ℝ, 0 < r →
            Module.finrank ℂ (operatorEigenspaceC Ω a r) =
              Module.finrank ℝ (operatorEigenspace (coefficientForm Ω A hA).associatedOperator r)

end Specs.NotesR057.P201.U060
