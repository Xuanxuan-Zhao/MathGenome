import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Resolution
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Graph
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.DirichletEigenbasis

open P201 P201Specs.Dirichlet P201.Elliptic P201.DirichletResolvent
open P201Specs.DirichletEigenbasis MeasureTheory Filter
open scoped ENNReal Matrix.Norms.Elementwise
open Specs.NotesR057.P201.U059
namespace Specs.NotesR057.P201.U060

/-- R057-P2-01-060. Lift the given real modes without changing their indexing
or multiplicities, including at positive values outside the spectrum. -/
def liftModes : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1))
    (hA : MemLp A ∞ (domainMeasure Ω)) (a : DenseForm ℂ (Hℂ Ω)),
    IsCoefficientFormC Ω A a →
    ∀ (b : HilbertBasis ℕ ℝ (Hℝ Ω)) (ev : ℕ → ℝ) (v : ℕ → Vℝ Ω),
    OperatorData Ω (coefficientForm Ω A hA) b ev v →
    ∃ e : HilbertBasis ℕ ℂ (Hℂ Ω), (∀ i, e i = ofRealH Ω (b i)) ∧
      (∀ i, 0 < ev i) ∧ Monotone ev ∧ Tendsto ev atTop atTop ∧
      (∀ i, Jℂ Ω (ofRealV Ω (v i)) = e i ∧ (e i, ev i • e i) ∈ (L Ω a).graph) ∧
      (∀ r : ℝ, 0 < r → {i | ev i = r}.Finite ∧
        operatorEigenspaceC Ω a r = Submodule.span ℂ (e '' {i | ev i = r}) ∧
        Module.finrank ℂ (operatorEigenspaceC Ω a r) = {i | ev i = r}.ncard ∧
        Module.finrank ℝ (operatorEigenspace (coefficientForm Ω A hA).associatedOperator r) =
          {i | ev i = r}.ncard)

end Specs.NotesR057.P201.U060
