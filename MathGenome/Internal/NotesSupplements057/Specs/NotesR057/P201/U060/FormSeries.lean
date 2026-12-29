import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U060.Resolution
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.DirichletEigenbasis

/-! R057-P2-01-060. Transfer the real form expansion to its complex lift. -/
open P201 P201Specs.Dirichlet P201Specs.DirichletEigenbasis MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise
open Specs.NotesR057.P201.U059
namespace Specs.NotesR057.P201.U060

def liftFormData : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1)),
    MemLp A ∞ (domainMeasure Ω) → Symmetric Ω A →
    ∀ (b : HilbertBasis ℕ ℝ (Hℝ Ω)) (ev : ℕ → ℝ) (w : ℕ → Vℝ Ω),
    (∀ i, 0 < ev i) → FormData Ω A b ev w →
    ∀ (e : HilbertBasis ℕ ℂ (Hℂ Ω)) (v : ℕ → Vℂ Ω),
    (∀ i, e i = ofRealH Ω (b i)) → (∀ i, v i = ofRealV Ω (w i)) →
    FormDataC Ω A e ev v

end Specs.NotesR057.P201.U060
