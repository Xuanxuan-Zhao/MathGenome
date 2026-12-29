import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Resolution
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Graph
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.DirichletEigenbasis

/-! R057-P2-01-060. Transfer of the spectral domain and action to complex L². -/
open MeasureTheory P201 P201Specs.Dirichlet P201.Elliptic P201.DirichletResolvent
open Specs.NotesR057.P201.U059
open scoped ENNReal Matrix.Norms.Elementwise
namespace Specs.NotesR057.P201.U060

def operatorSeries : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1))
    (hA : MemLp A ∞ (domainMeasure Ω)) (a : DenseForm ℂ (Hℂ Ω)),
    IsCoefficientFormC Ω A a →
    ∀ (b : HilbertBasis ℕ ℝ (Hℝ Ω)) (ev : ℕ → ℝ) (v : ℕ → Vℝ Ω),
    P201Specs.DirichletEigenbasis.OperatorData Ω (coefficientForm Ω A hA) b ev v →
    ∀ e : HilbertBasis ℕ ℂ (Hℂ Ω), (∀ i, e i = ofRealH Ω (b i)) →
    (∀ x : Hℂ Ω, x ∈ (L Ω a).domain ↔
      Summable (fun i => ev i ^ 2 * ‖coeffC Ω e i x‖ ^ 2)) ∧
    (∀ x : (L Ω a).domain,
      HasSum (fun i => ((ev i : ℂ) * coeffC Ω e i x.val) • e i) (L Ω a x))

end Specs.NotesR057.P201.U060
