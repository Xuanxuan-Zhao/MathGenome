import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CutCharts

open SmoothManifolds.ModelData
open scoped Topology
namespace IndexGeometry.TOP08.NormalShearChartsSpec

def exists_chart : Prop :=
  ∀ {n : ℕ} {Y : Set (Fin (n+1) → ℝ)} (x : ↥Y)
    (v : Fin (n+1) → ℝ) (p : (Fin (n+1) → ℝ) → ℝ),
    v ≠ 0 → Continuous p →
    (∀ y t, p (y + (t : ℝ) • v) = p y + t) →
    (∀ᶠ y in 𝓝 x.val, y ∈ Y ↔ 0 ≤ p y) →
    ∃ (a : ModelChart (n+1) .halfSpace ↥Y)
      (G : Set ((Fin (n+1) → ℝ) →ᵃ[ℝ] ℝ))
      (m : ((Fin (n+1) → ℝ) × ℝ) →ᵃ[ℝ] (Fin (n+1) → ℝ)),
      x ∈ a.source ∧ G.Finite ∧
      (∀ z : ↥Y, z ∈ a.source ↔ ∀ g ∈ G, 0 < g z.val) ∧
      Function.Injective (fun y => m (y, p y)) ∧
      (∀ z ∈ a.source, m (z.val, p z.val) = (a z).val) ∧
      ∀ z ∈ a.source, (a z).val ∉ interior (modelSet (n+1) .halfSpace) ↔
        z.val ∈ frontier Y

end IndexGeometry.TOP08.NormalShearChartsSpec
