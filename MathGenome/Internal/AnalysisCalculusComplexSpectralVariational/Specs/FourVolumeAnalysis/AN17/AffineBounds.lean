import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Sobolev

open TopologicalSpace VariationalNotes.Sobolev
namespace FourVolumeAnalysis.AN17.AffineBounds.Spec

/-- Full Sobolev norm control on the zero-trace subspace. -/
def ZeroEstimate : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)),
    Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (m : ℕ) (p : Exponent), 1 < p.real →
      ∃ C : ℝ, 0 < C ∧ ∀ v : W1pZero Ω m p,
        ‖v‖ ≤ C * ‖gradient Ω m p v.val‖

/-- Uniform gradient bounds at fixed trace give Sobolev boundedness
and relative compactness of the values in strong Lp. -/
def AffineCompactness : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (Ω : Opens (Domain d)),
    Bornology.IsBounded (Ω : Set (Domain d)) →
    ∀ (m : ℕ) (p : Exponent), 1 < p.real →
    ∀ (u₀ : W1p Ω m p) (A : Set (W1p Ω m p)),
      A ⊆ affineClass Ω m p u₀ →
      Bornology.IsBounded (gradient Ω m p '' A) →
      Bornology.IsBounded A ∧ IsCompact (closure (value Ω m p '' A))

end FourVolumeAnalysis.AN17.AffineBounds.Spec
