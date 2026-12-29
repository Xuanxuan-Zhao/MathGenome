import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Objects
import MathGenome.Internal.LinearPDE.P201.Elliptic.DirichletResolvent

/-! R057-P2-01-059. The unshifted graph and its real components. -/
open MeasureTheory P201 P201Specs.Dirichlet P201.Elliptic P201.DirichletResolvent
open scoped ENNReal Matrix.Norms.Elementwise
namespace Specs.NotesR057.P201.U059
set_option maxHeartbeats 1000000

def exists_coefficientFormC : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1)),
    MemLp A ∞ (domainMeasure Ω) →
    ∃ a : DenseForm ℂ (Hℂ Ω), IsCoefficientFormC Ω A a

def graph_variational : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1))
    (a : DenseForm ℂ (Hℂ Ω)), IsCoefficientFormC Ω A a →
    ∀ x f : Hℂ Ω, (x, f) ∈ (L Ω a).graph ↔
      ∃ u : Vℂ Ω, Jℂ Ω u = x ∧ ∀ v : Vℂ Ω, B Ω A u v = inner ℂ (Jℂ Ω v) f

def variational_components : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1)),
    MemLp A ∞ (domainMeasure Ω) → ∀ (u : Vℂ Ω) (f : Hℂ Ω),
    (∀ v : Vℂ Ω, B Ω A u v = inner ℂ (Jℂ Ω v) f) ↔
      Solves Ω A (pivot Ω (reH Ω f)) (reV Ω u).val ∧
      Solves Ω A (pivot Ω (imH Ω f)) (imV Ω u).val

def graph_components : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1))
    (hA : MemLp A ∞ (domainMeasure Ω)) (a : DenseForm ℂ (Hℂ Ω)),
    IsCoefficientFormC Ω A a → ∀ x f : Hℂ Ω,
    (x, f) ∈ (L Ω a).graph ↔
      (reH Ω x, reH Ω f) ∈ (coefficientForm Ω A hA).associatedOperator.graph ∧
      (imH Ω x, imH Ω f) ∈ (coefficientForm Ω A hA).associatedOperator.graph

end Specs.NotesR057.P201.U059
