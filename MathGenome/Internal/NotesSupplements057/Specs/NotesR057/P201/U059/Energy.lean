import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Objects

/-! R057-P2-01-059. Energy on the complex zero-trace space. -/
open MeasureTheory P201 P201Specs.Dirichlet
open scoped ENNReal Matrix.Norms.Elementwise ComplexConjugate
namespace Specs.NotesR057.P201.U059
set_option maxHeartbeats 900000

def B_bounded : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1)),
  MemLp A ∞ (domainMeasure Ω) →
  ∃ T : Vℂ Ω →L[ℂ] Vℂ Ω →L⋆[ℂ] ℂ, ∀ u v, T u v = B Ω A u v

def B_integrable : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1)),
  MemLp A ∞ (domainMeasure Ω) → ∀ (u v : Vℂ Ω) (i j : Fin (m+1)),
  Integrable (fun x => complexMatrix A x i j * hFirstDerivative u.val j x *
    conj (hFirstDerivative v.val i x)) (domainMeasure Ω)

def B_split : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1)),
  MemLp A ∞ (domainMeasure Ω) → ∀ u v : Vℂ Ω,
  let R := fun x y : Vℝ Ω => ellipticEnergyForm Ω A x.val y.val
  B Ω A u v =
    ((R (reV Ω u) (reV Ω v) + R (imV Ω u) (imV Ω v) : ℝ) : ℂ) +
    Complex.I * ((R (imV Ω u) (reV Ω v) - R (reV Ω u) (imV Ω v) : ℝ) : ℂ)

def B_hermitian : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1)),
  MemLp A ∞ (domainMeasure Ω) → Symmetric Ω A →
  ∀ u v, conj (B Ω A u v) = B Ω A v u

def B_diagonal : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (A : MatrixField (m+1)),
  MemLp A ∞ (domainMeasure Ω) → Symmetric Ω A → ∀ u : Vℂ Ω,
  B Ω A u u = ((ellipticEnergyForm Ω A (reV Ω u).val (reV Ω u).val +
    ellipticEnergyForm Ω A (imV Ω u).val (imV Ω u).val : ℝ) : ℂ)

def B_coercive : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)),
  Bornology.IsBounded (Ω : Set (Space (m+1))) →
  ∃ C : ℝ, 0 < C ∧ (∀ u : Vℝ Ω, ‖u‖ ≤ C * ‖hGradient u.val‖) ∧
    ∀ A : MatrixField (m+1), MemLp A ∞ (domainMeasure Ω) →
    ∀ κ : ℝ, 0 < κ → Elliptic Ω A κ →
    0 < κ / C ^ 2 ∧ ∀ u, (κ / C ^ 2) * ‖u‖ ^ 2 ≤ (B Ω A u u).re

def B_hilbert : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)),
  Bornology.IsBounded (Ω : Set (Space (m+1))) →
  ∀ A : MatrixField (m+1), MemLp A ∞ (domainMeasure Ω) → Symmetric Ω A →
  ∀ κ : ℝ, 0 < κ → Elliptic Ω A κ →
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (e : Vℂ Ω ≃L[ℂ] E), ∀ u v, inner ℂ (e v) (e u) = B Ω A u v

end Specs.NotesR057.P201.U059
