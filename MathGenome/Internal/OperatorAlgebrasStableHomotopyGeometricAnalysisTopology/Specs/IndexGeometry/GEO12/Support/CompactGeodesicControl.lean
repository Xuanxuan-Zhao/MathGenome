import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupportDistribution

namespace Specs.IndexGeometry.GEO12.CompactGeodesicControl
open _root_.IndexGeometry.GEO12.SupportDistribution Set

def control : Prop :=
  ∀ {m n} (U : Set (Domain m n)) (g : MetricField m n), Regular U g →
  ∀ (P : Flow m n) (T : Set (Domain m n)), IsCompact T → T ⊆ U →
  (∀ C : Set (Domain m n), IsCompact C → C ⊆ U →
    IsCompact {p : Domain m n × V n | p.1 ∈ C ∧ speed g p.1 p.2 = 1}) →
  (∀ k i j, ContinuousOn (fun z => gamma g z k i j) U) →
  ∀ ok : Domain m n → V n → ℝ → Prop,
  (∀ C : Set (Domain m n), IsCompact C → C ⊆ U →
    ∃ b > (0 : ℝ), ∀ z ∈ C, ∀ v, speed g z v = 1 →
      P z v 0 = (z.2,v) ∧ ∀ s : ℝ, |s| < b →
        ok z v s ∧ spray U g P z v s ∧ speed g (z.1,(P z v s).1) (P z v s).2 = 1) →
  ∃ (K S : Set (Domain m n)) (η : Domain m n → ℝ) (a D A : ℝ),
    IsCompact K ∧ IsCompact S ∧ T ⊆ K ∧ K ⊆ S ∧ S ⊆ U ∧
    Continuous η ∧ (∀ z ∈ K, η z = 1) ∧ tsupport η ⊆ S ∧
    0 < a ∧ 0 ≤ D ∧ 0 ≤ A ∧
    (∀ z ∈ S, ∀ v, speed g z v = 1 → ∀ s : ℝ, |s| < a →
      ok z v s ∧ (z ∈ T → (z.1,(P z v s).1) ∈ K) ∧
      ((z.1,(P z v s).1) ∈ T → z ∈ K)) ∧
    ∀ z ∈ K, ∀ v, speed g z v = 1 → P z v 0 = (z.2,v) ∧
      ∀ s : ℝ, |s| < a →
        let y := (z.1,(P z v s).1)
        let w := (P z v s).2
        spray U g P z v s ∧ y ∈ S ∧ ‖w‖ ≤ D ∧
          ‖(fun k => -(∑ i, ∑ j, gamma g y k i j * w i * w j) : V n)‖ ≤ A

end Specs.IndexGeometry.GEO12.CompactGeodesicControl
