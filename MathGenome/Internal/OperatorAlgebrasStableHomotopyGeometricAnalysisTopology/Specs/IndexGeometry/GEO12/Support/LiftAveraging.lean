import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LiftBundleGeometry

noncomputable section
namespace IndexGeometry.GEO12.LiftAveraging
open Psi LiftBundleGeometry

def SymbolIntertwines {K : CompactGroup} {M : Manifold} {z : BaseAction K M}
    {D T : SmoothBundle M ℂ} (U : LinearAction z D) (V : LinearAction z T)
    (σ : Symbol D T) : Prop :=
  ∀ g x ξ, ξ ≠ 0 → ∀ w,
    σ (z.act g x) (pushCov (z := z) g x ξ) (U.map g x w) = V.map g x (σ x ξ w)

namespace Spec
def averageApproximation : Prop := LiftApproximation.Spec.averaging →
  ∀ {K : CompactGroup} {M : Manifold}, Closed M → ∀ {z : BaseAction K M}
    {D T : SmoothBundle M ℂ} (U : LinearAction z D) (V : LinearAction z T)
    {P σ Q a}, Intertwines U V P → SymbolIntertwines U V σ →
    Approximation P σ Q a → Average U V P σ Q a

def productApproximation : Prop := LiftApproximation.Spec.averaging →
  ∀ (d : BundleData) (G : ProductAction d) {H W h w Q R a b},
    SliceLift d H W → LiftedSymbol d h w →
    Approximation H h Q a → Approximation W w R b →
    (SymbolIntertwines G.src G.hor h ∧ SymbolIntertwines G.src G.ver w) ∧
    Average G.src G.hor H h Q a ∧ Average G.src G.ver W w R b
end Spec
end IndexGeometry.GEO12.LiftAveraging
