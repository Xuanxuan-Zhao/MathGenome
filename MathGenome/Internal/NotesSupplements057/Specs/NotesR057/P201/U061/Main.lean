import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Main
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Main
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U061.Rayleigh
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.DirichletMinMax

open P201 P201.Elliptic P201.DirichletResolvent MeasureTheory
open P201Specs.Dirichlet P201Specs.DirichletEigenbasis
open scoped ENNReal Matrix.Norms.Elementwise
open Specs.NotesR057.P201.U059 Specs.NotesR057.P201.U060
namespace Specs.NotesR057.P201.U061

set_option maxHeartbeats 2000000

/-- R057-P2-01-061. Index k corresponds to j = k+1. The two variational
formulas use one enumeration, and the complex inverse and eigenvectors
refer to the same associated operator. -/
def dirichlet_spectrum_minmaxC : Prop :=
  P201Specs.DirichletMinMax.Statement ∧
  ∀ (m : ℕ) (Ω : Domain (m + 1)), IsBoundedLipschitzOpen Ω →
    (Ω : Set (Space (m + 1))).Nonempty →
    ∀ (A : MatrixField (m + 1)) (hA : MemLp A ∞ (domainMeasure Ω))
      (κ : ℝ), 0 < κ → Elliptic Ω A κ → Symmetric Ω A →
    Function.Injective (Jℂ Ω) ∧
    (∀ u : Vℂ Ω, B Ω A u u = ((B Ω A u u).re : ℂ)) ∧
    ∃ (a : DenseForm ℂ (Hℂ Ω)) (S : Hℂ Ω →L[ℂ] Hℂ Ω)
      (b : HilbertBasis ℕ ℝ (Hℝ Ω)) (ev : ℕ → ℝ) (w : ℕ → Vℝ Ω)
      (e : HilbertBasis ℕ ℂ (Hℂ Ω)) (v : ℕ → Vℂ Ω),
      IsCoefficientFormC Ω A a ∧
      (∀ x f, (x, f) ∈ (L Ω a).graph ↔ x = S f) ∧
      IsCompactOperator S ∧ S.adjoint = S ∧
      (∀ f, 0 ≤ (inner ℂ f (S f)).re) ∧ Function.Injective S ∧ DenseRange S ∧
      OperatorData Ω (coefficientForm Ω A hA) b ev w ∧ FormData Ω A b ev w ∧
      P201Specs.DirichletMinMax.MinMaxData Ω A ev w ∧
      P201Specs.DirichletMinMax.InfimumFormula Ω A ev ∧
      (∀ i, e i = ofRealH Ω (b i)) ∧ (∀ i, v i = ofRealV Ω (w i)) ∧
      OperatorDataC Ω a e ev v ∧ FormDataC Ω A e ev v ∧
      (∀ r : ℝ, 0 < r →
        Module.finrank ℂ (operatorEigenspaceC Ω a r) =
          Module.finrank ℝ (operatorEigenspace (coefficientForm Ω A hA).associatedOperator r)) ∧
      ∀ k : ℕ, Module.finrank ℂ (Wₖ Ω v k) = k + 1 ∧
        MaximumC Ω A (Wₖ Ω v k) (ev k) ∧
        (∀ W : Submodule ℂ (Vℂ Ω), Module.finrank ℂ W = k + 1 →
          (∃ r, MaximumC Ω A W r) ∧ (∀ r, MaximumC Ω A W r → ev k ≤ r)) ∧
        ev k = sInf {r : ℝ | ∃ W : Submodule ℂ (Vℂ Ω),
          Module.finrank ℂ W = k + 1 ∧ MaximumC Ω A W r}

end Specs.NotesR057.P201.U061
