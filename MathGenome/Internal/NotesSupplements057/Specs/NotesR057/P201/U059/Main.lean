import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Inverse

/-! R057-P2-01-059. The complex Dirichlet inverse and its distributional graph. -/
open MeasureTheory P201 P201Specs.Dirichlet P201.Elliptic
open scoped ENNReal Matrix.Norms.Elementwise
namespace Specs.NotesR057.P201.U059
set_option maxHeartbeats 1800000

def empty_spaces : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)), (Ω : Set (Space (m+1))) = ∅ →
    (∀ f : Hℂ Ω, f = 0) ∧ (∀ u : Vℂ Ω, u = 0)

def compact_dirichlet_inverse : Prop :=
  ∀ {m : ℕ} (Ω : Domain (m+1)), IsBoundedLipschitzOpen Ω →
  ∀ A : MatrixField (m+1), MemLp A ∞ (domainMeasure Ω) →
  ∀ κ : ℝ, 0 < κ → Elliptic Ω A κ → Symmetric Ω A →
  Function.Injective (Jℂ Ω) ∧ DenseRange (Jℂ Ω) ∧ IsCompactOperator (Jℂ Ω) ∧
  ∃ a : DenseForm ℂ (Hℂ Ω), IsCoefficientFormC Ω A a ∧
  ∃ T : Hℂ Ω →L[ℂ] Vℂ Ω,
    (∀ f u, (∀ v, B Ω A u v = inner ℂ (Jℂ Ω v) f) ↔ u = T f) ∧
    (∃ R : Hℝ Ω →L[ℝ] Vℝ Ω,
      (∀ f (u : Vℝ Ω), Solves Ω A (pivot Ω f) u.val ↔ u = R f) ∧
      ∀ f, T f = pairV Ω (R (reH Ω f)) (R (imH Ω f))) ∧
    let S := (Jℂ Ω).comp T
    (∀ x f, (x, f) ∈ (L Ω a).graph ↔
      ∃ u : Vℂ Ω, Jℂ Ω u = x ∧ negativeDivergenceC Ω A u = regularDistribution Ω f) ∧
    (∀ x f, (x, f) ∈ (L Ω a).graph ↔
      ∃ u : Vℂ Ω, Jℂ Ω u = x ∧ ∀ v, B Ω A u v = inner ℂ (Jℂ Ω v) f) ∧
    (∀ x f, (x, f) ∈ (L Ω a).graph ↔ x = S f) ∧
    ((L Ω a).domain : Set (Hℂ Ω)) = Set.range S ∧
    Dense ((L Ω a).domain : Set (Hℂ Ω)) ∧
    L Ω a = (L Ω a).adjoint ∧
    (∀ x : (L Ω a).domain, 0 ≤ (inner ℂ (x : Hℂ Ω) (L Ω a x)).re) ∧
    IsCompactOperator S ∧ S.adjoint = S ∧
    (∀ f, 0 ≤ (inner ℂ f (S f)).re) ∧ Function.Injective S ∧ DenseRange S ∧
    (∀ f, ∃ h : S f ∈ (L Ω a).domain, L Ω a ⟨S f, h⟩ = f) ∧
    (∀ x : (L Ω a).domain, S (L Ω a x) = (x : Hℂ Ω))

end Specs.NotesR057.P201.U059
