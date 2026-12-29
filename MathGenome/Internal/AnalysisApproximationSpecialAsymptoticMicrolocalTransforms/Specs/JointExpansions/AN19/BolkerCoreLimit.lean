import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BolkerPrincipalDensity

open TopologicalSpace Filter Topology MeasureTheory
namespace JointExpansions.AN19.Bolker.PrincipalDensity.CoreLimit

def Expected.integrate : Prop :=
  ∀ {l n r : ℕ} {X : Opens (E n)} {Y : Opens (E l)}
    (F : Family Y X r) (C : Set (Rel l n)) (m : ℝ),
    Hyp F C m → n ≤ l → ∀ z : E n × E n, z.1 ∈ X → z.2 ≠ 0 →
    ∀ (d : ℕ) (P : Fin d → Piece l n),
    (∀ k, Piece.Valid F (P k) z C) →
    (∀ c ∈ relevant F, c.2 = object z → ∑ k, (P k).share z c = 1) →
    ∀ β : ∀ i j, Cross l n (F.N i) (F.N j) → ℝ,
    (∀ i j, Window F i j z (β i j)) →
    ∀ u : TestSpace X, (∀ᶠ x in 𝓝 z.1, u x = 1) →
    Tendsto (coreSum F z u β) atTop
      (𝓝 (∑ k, ∫ t in (P k).U, pairSum F (P k) z t))

end JointExpansions.AN19.Bolker.PrincipalDensity.CoreLimit
