import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Graph

/-! R057-P2-01-059. Complex inverse, including the empty domain. -/
open MeasureTheory P201 P201Specs.Dirichlet P201.Elliptic
open scoped ENNReal Matrix.Norms.Elementwise
namespace Specs.NotesR057.P201.U059
set_option maxHeartbeats 1200000

def inverse : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)), IsBoundedLipschitzOpen Ω →
  ∀ A : MatrixField (m+1), MemLp A ∞ (domainMeasure Ω) →
  ∀ κ : ℝ, 0 < κ → Elliptic Ω A κ → Symmetric Ω A →
  ∀ a : DenseForm ℂ (Hℂ Ω), IsCoefficientFormC Ω A a →
  ∃ T : Hℂ Ω →L[ℂ] Vℂ Ω,
    (∀ f u, (∀ v, B Ω A u v = inner ℂ (Jℂ Ω v) f) ↔ u = T f) ∧
    (∃ R : Hℝ Ω →L[ℝ] Vℝ Ω,
      (∀ f (u : Vℝ Ω), Solves Ω A (pivot Ω f) u.val ↔ u = R f) ∧
      ∀ f, T f = pairV Ω (R (reH Ω f)) (R (imH Ω f))) ∧
    let S := (Jℂ Ω).comp T
    (∀ x f, (x, f) ∈ (L Ω a).graph ↔ S f = x) ∧
    Function.Injective S ∧ DenseRange S ∧ S.adjoint = S ∧
    (∀ f, 0 ≤ (inner ℂ f (S f)).re) ∧
    (IsCompactOperator (Jℂ Ω) → IsCompactOperator S) ∧ IsCompactOperator S ∧
    (∀ x f, (x, f) ∈ (L Ω a).adjoint.graph ↔ S.adjoint f = x) ∧
    L Ω a = (L Ω a).adjoint ∧
    ((L Ω a).domain : Set (Hℂ Ω)) = Set.range S ∧
    Dense ((L Ω a).domain : Set (Hℂ Ω)) ∧
    (∀ x : (L Ω a).domain, 0 ≤ (inner ℂ (x : Hℂ Ω) (L Ω a x)).re)

end Specs.NotesR057.P201.U059
