import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.YamabeIdentities
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalSchauder

noncomputable section
open Set
namespace Specs.IndexGeometry.GEO12.Yamabe
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Yamabe _root_.IndexGeometry.GEO12.Sobolev

/-- On each compact coordinate set the constants are uniform over all translated
slabs, including their terminal slices. The delay may equal the slab length. -/
def bootstrap : Prop :=
  ∀ (M : Manifold) (g₀ : RiemannianMetric M) (z : M) (K : Set (X M)),
    IsCompact K → K ⊆ (chart z).target →
    ∀ (lo hi B T δ : ℝ), 0 < lo → lo ≤ hi → 0 ≤ B → 0 < δ → δ ≤ T →
    ∃ α ∈ Ioo (0 : ℝ) 1, ∃ H : ℝ, 0 < H ∧ ∃ C : ℕ → ℝ,
    ∀ (P : ChartPartition M) (I : Set ℝ) (g : ℝ → RiemannianMetric M)
      (u : ℝ → M → ℝ) (a b : ℝ),
      flow P I g₀ g → factor I g₀ g u →
      Icc a b ⊆ I → δ ≤ b - a → b - a ≤ T →
      (∀ t ∈ Icc a b, |r P (g t)| ≤ B ∧ ∀ x, u t x ∈ Icc lo hi) →
      let U := fun t x => u t ((chart z).symm x)
      (∀ t ∈ Icc (a + δ) b, ∀ s ∈ Icc (a + δ) b, ∀ x ∈ K, ∀ y ∈ K,
        |U t x - U s y| ≤ H * (dist x y + Real.sqrt |t-s|) ^ α) ∧
      ∀ k : ℕ, ∀ t ∈ Icc (a + δ) b, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ k (U t) x‖ ≤ C k

end Specs.IndexGeometry.GEO12.Yamabe
