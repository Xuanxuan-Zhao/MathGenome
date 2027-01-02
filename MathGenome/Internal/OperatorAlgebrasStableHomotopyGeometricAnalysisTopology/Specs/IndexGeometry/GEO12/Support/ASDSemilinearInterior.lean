import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.InteriorLp

noncomputable section
open MeasureTheory Set P201Specs P201Specs.Elliptic.LocalW2p
open scoped NNReal ENNReal ContDiff
namespace IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior

structure QuadraticSource (Ω : Domain 4) (s : ℕ) where
  c : Fin s → Fin s → Fin s → SmoothCoefficient ℝ Ω
  d : Fin s → Fin s → Fin s → Fin 4 → SmoothCoefficient ℝ Ω

def residual {Ω : Domain 4} {s : ℕ} (L : InteriorLp.System Ω s)
    (F : QuadraticSource Ω s) (u : InteriorLp.Data 4 s) (k : Fin s) : Distribution ℝ Ω :=
  L.apply (fun l => regularDistribution Ω (u l)) k -
    (∑ l, ∑ m, distributionMultiply (F.c k l m)
      (regularDistribution Ω (fun z => u l z * u m z))) -
    ∑ l, ∑ m, ∑ i, distributionMultiply (F.d k l m i)
      (distributionDerivative {i} (regularDistribution Ω (fun z => u l z * u m z)))

def Spec.smoothInterior : Prop :=
  ∀ {Ω : Domain 4} {s : ℕ} (L : InteriorLp.System Ω s) (F : QuadraticSource Ω s),
    (∃ x r, (Ω : Set (Space 4)) = Metric.ball x r) →
    (∀ U : Domain 4, RelativelyCompactIn U Ω → ∃ lam, 0 < lam ∧ L.EllipticOn U lam) →
    ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))], 4 < q →
    ∀ {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
      {O : Set J}, IsOpen O →
    ∀ (u : J → InteriorLp.Data 4 s) (w : J → Fin s → W ℝ Ω 1 q),
      (∀ k, ContDiffOn ℝ ∞ (fun h => w h k) O) →
      (∀ h ∈ O, ∀ k, ContinuousOn (u h k) Ω) →
      (∀ h ∈ O, ∀ k, (P102.U4.sobolevUnderlying (w h k) : Space 4 → ℝ)
        =ᵐ[domainMeasure Ω] u h k) →
      (∀ h ∈ O, ∀ k, residual L F (u h) k = 0) →
      ∀ k, ContDiffOn ℝ ∞ (fun y : J × Space 4 => u y.1 k y.2) (O ×ˢ (Ω : Set (Space 4)))

end IndexGeometry.GEO12.ASD.Obstruction.Bootstrap.Interior
