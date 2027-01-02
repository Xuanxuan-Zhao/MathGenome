import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LocalizedSobolevPullback

open MeasureTheory TopologicalSpace Set ExpandedFA.Sobolev
open Specs.ExpandedFA.Sobolev.WeakDerivativeSpaces
open IndexGeometry.GEO12 IndexGeometry.GEO12.Sobolev
open scoped ENNReal

namespace Specs.IndexGeometry.GEO12.Support.BundleOverlapTransport

def bundleOverlapTransport : Prop :=
  ∀ {M : Manifold} [CompactSpace M] {K : Type} [RCLike K]
    {E : SmoothBundle M K} (P : Partition E univ) (b : M) (k : Fin E.rank)
    (χ : M → ℝ), ScalarOn M univ χ → tsupport χ ⊆ patch E b →
  ∀ (j : Fin P.count) (i : Fin E.rank) (D : Opens (X M)),
    (D : Set (X M)) = domain E (P.center j) (univ ∩ M.model.interior M) →
  ∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ →
  ∃ T : SobolevSpace K M.dim ⊤ 1 p →L[K] SobolevSpace K M.dim D 1 p,
    ∀ (u : SobolevSpace K M.dim ⊤ 1 p) (f : X M → K), ContDiff ℝ (⊤ : ℕ∞) f →
    u.val (zeroIndex M.dim 1) =ᵐ[volume] f →
    (T u).val (zeroIndex M.dim 1) =ᵐ[volume.restrict (D : Set (X M))]
      component P (fun x => ((χ x : K) * f (chart b x)) •
        (E.coord b x).symm (Pi.single k 1)) j i

end Specs.IndexGeometry.GEO12.Support.BundleOverlapTransport
