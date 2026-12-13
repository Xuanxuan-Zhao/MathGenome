import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaContinuous
import Mathlib.GroupTheory.Sylow

namespace GeoVolumeTwo.EtaSylowTransfer
open GaloisFormalization.GH.Model
universe u v

/-- Sylow images in all quotients by open normal subgroups. -/
def SylowImages {G : Type u} [Group G] [TopologicalSpace G] (p : ℕ) (S : Subgroup G) : Prop :=
  ∀ U : OpenNormalSubgroup G, ∃ P : Sylow p (G ⧸ U.toSubgroup),
    S.map (QuotientGroup.mk' U.toSubgroup) = P.toSubgroup

namespace Specs
def existence : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (p : ℕ) [Fact p.Prime],
    ∃ S : Subgroup G, IsClosed (S : Set G) ∧ SylowImages p S ∧
      ∀ V : OpenNormalSubgroup S, IsPGroup p (S ⧸ V.toSubgroup)

def transfer : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] (p : ℕ) [Fact p.Prime]
    (S : Subgroup G), IsClosed (S : Set G) → SylowImages p S →
    ∀ (M : Type v) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction G M] [ContinuousSMul G M],
      (∀ m : M, ∃ n : ℕ, (p ^ n) • m = 0) →
      Function.Injective (continuousRestriction G M S 2)
end Specs
end GeoVolumeTwo.EtaSylowTransfer
