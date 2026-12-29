import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1038.Normal

open Set TopologicalSpace MeasureTheory ExpandedFA.Distributions ExpandedFA.Sobolev

namespace Specs.NotesR057.D16.U1038

/-- R057-D16-1038. Components on either oriented C¹ graph, including n = 0. -/
def graphNormalType : Prop :=
  ∀ {n : ℕ} (Ω W : Opens (Domain (n+1))) (i : Fin (n+1))
    {g : Domain n → ℝ}, ContDiff ℝ 1 g →
    ∀ {ν : Fin (n+1) → Domain (n+1) → ℝ}, NormalValue Ω ν →
    ∀ σ : ℝ, σ ^ 2 = 1 →
    (∀ y ∈ W, y ∈ Ω ↔ σ * (y i - g (i.removeNth y)) < 0) →
    (∀ y ∈ W, y ∈ frontier (Ω : Set (Domain (n+1))) ↔ g (i.removeNth y) = y i) →
    ∀ x ∈ W, x ∈ frontier (Ω : Set (Domain (n+1))) →
    ν i x = σ / Real.sqrt (1 + ∑ k : Fin n,
      (fderiv ℝ g (i.removeNth x) (coordinateVector k)) ^ 2) ∧
    ∀ k : Fin n, ν (i.succAbove k) x =
      -(σ * fderiv ℝ g (i.removeNth x) (coordinateVector k)) /
        Real.sqrt (1 + ∑ l : Fin n, (fderiv ℝ g (i.removeNth x) (coordinateVector l)) ^ 2)

/-- R057-D16-1038. Surface flux in the height and base directions. -/
def graphFluxType : Prop :=
  ∀ {n : ℕ} (Ω W : Opens (Domain (n+1))) (i : Fin (n+1))
    {g : Domain n → ℝ}, ContDiff ℝ 1 g →
    ∀ {ν : Fin (n+1) → Domain (n+1) → ℝ}, NormalValue Ω ν →
    ∀ σ : ℝ, σ ^ 2 = 1 →
    (∀ y ∈ W, y ∈ Ω ↔ σ * (y i - g (i.removeNth y)) < 0) →
    (∀ y ∈ W, y ∈ frontier (Ω : Set (Domain (n+1))) ↔ g (i.removeNth y) = y i) →
    ∀ {f : Domain (n+1) → ℝ}, Continuous f → tsupport f ⊆ W →
    (∫ y, f y * ν i y ∂Trace.surfaceMeasure Ω) =
      σ * (∫ z, f (i.insertNth (g z) z) ∂volume) ∧
    ∀ k : Fin n, (∫ y, f y * ν (i.succAbove k) y ∂Trace.surfaceMeasure Ω) =
      (-σ) * (∫ z, f (i.insertNth (g z) z) * fderiv ℝ g z (coordinateVector k) ∂volume)

end Specs.NotesR057.D16.U1038
