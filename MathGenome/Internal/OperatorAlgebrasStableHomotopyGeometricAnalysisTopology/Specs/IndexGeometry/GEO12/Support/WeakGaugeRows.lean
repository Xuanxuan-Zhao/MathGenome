import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakGaugeGain

noncomputable section
open MeasureTheory P201Specs P201Specs.Elliptic.LocalW2p
open IndexGeometry.GEO12 IndexGeometry.GEO12.WeakGaugeGain

def Specs.IndexGeometry.GEO12.WeakGaugeRows.synthesize : Prop :=
  ∀ {V : Domain 4} {r n : ℕ} (A : Fin 4 → GaugeSpaces.Coeff V 2 r 1)
    (e : Coordinates r n) (H : Fin 4 → Fin 4 → SmoothCoefficient ℝ V),
    let u := components e A
    let d := gradients e A
    let R := regularDistribution (𝕜 := ℝ) V
    (∀ l, LocallyMemLp V 4 (u l)) →
    (∀ i l, MemLp (d i l) 2 (domainMeasure V)) →
    (∀ l i, distributionDerivative {i} (R (u l)) = R (d i l)) →
    (∀ (E : Type) [AddCommGroup E] [Module ℝ E] (Q : Distribution ℝ V →ₗ[ℝ] E),
      (∀ g l, Q (distributionMultiply g (R (u l))) = 0) →
      (∀ g i l, Q (distributionMultiply g (R (d i l))) = 0) →
      (∀ g j l, Q (distributionMultiply g (R (u j * u l))) = 0) →
      (∀ g j i l, Q (distributionMultiply g (R (u j * d i l))) = 0) →
      (∀ g s j l, Q (distributionMultiply g (R (u s * u j * u l))) = 0) →
      ∀ k, Q (∑ i, ∑ s, distributionMultiply (H i s)
        (distributionDerivative {s} (distributionDerivative {i} (R (u k))))) = 0) →
    ∃ (L : InteriorLp.System V n) (N : Nonlinearity V n), L.a = H ∧
      ∀ k, L.apply (fun l => R (u l)) k = R (N.apply u d k)
