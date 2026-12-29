import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch12.SchwarzChristoffel

open Set D12Complex D12Complex.PolygonVertex D12Complex.SchwarzChristoffel

namespace Specs.NotesR057.D12.U135

/-- R057-D12-135. Infinity maps to an interior side point. -/
def sideAngleDefect : Prop :=
  ∀ (n : ℕ) (P : Set ℂ) (v : Fin n → ℂ) (α : Fin n → ℝ)
    (F G : ℂ → ℂ) (a : Fin n → ℝ), PolygonGeometry P v α →
    BiholomorphicPair halfPlane P F G →
    ∀ e : compactifiedClosedHalfPlane ≃ₜ closure P,
      (∀ (z : ℂ) (hz : z ∈ closedHalfPlane),
        (e ⟨sphereFinite z, Or.inr ⟨z, hz, rfl⟩⟩ : ℂ) = F z) →
      StrictMono a → (∀ j, F (a j) = v j) →
      (e ⟨sphereInfty, Or.inl rfl⟩ : ℂ) ∉ range v →
      (∑ j, (1 - α j)) = 2

/-- R057-D12-135. Infinity maps to the last of the n + 1 vertices. -/
def lastVertexAngleDefect : Prop :=
  ∀ (n : ℕ) (P : Set ℂ) (v : Fin (n+1) → ℂ) (α : Fin (n+1) → ℝ)
    (F G : ℂ → ℂ) (a : Fin n → ℝ), PolygonGeometry P v α →
    BiholomorphicPair halfPlane P F G →
    ∀ e : compactifiedClosedHalfPlane ≃ₜ closure P,
      (∀ (z : ℂ) (hz : z ∈ closedHalfPlane),
        (e ⟨sphereFinite z, Or.inr ⟨z, hz, rfl⟩⟩ : ℂ) = F z) →
      StrictMono a → (∀ j, F (a j) = v j.castSucc) →
      (e ⟨sphereInfty, Or.inl rfl⟩ : ℂ) = v (Fin.last n) →
      (∑ j : Fin n, (1 - α j.castSucc)) = α (Fin.last n) + 1 ∧
      (∑ j, (1 - α j)) = 2

end Specs.NotesR057.D12.U135
