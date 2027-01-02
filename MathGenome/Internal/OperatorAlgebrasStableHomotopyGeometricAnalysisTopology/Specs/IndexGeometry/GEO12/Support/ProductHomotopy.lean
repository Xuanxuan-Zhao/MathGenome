import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductCorners
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ProductSumApproximation

noncomputable section
namespace IndexGeometry.GEO12.ProductHomotopy
open CompactProduct LiftBundleGeometry Psi Set

variable {d : BundleData} {c : Corners d}

def PathProperties (p : Grid c) (S : SumBundle d.D.total c.fourth.total)
    (T : SumBundle d.H.total d.W.total) : Prop :=
    (∀ b j, ContinuousOn
      (fun z : ℝ × d.M × (Fin d.M.dim → ℝ) × (Fin S.bundle.rank → ℂ) =>
        T.bundle.coord b z.2.1 (p.path S T z.1 z.2.1 (dualCoord b z.2.1 z.2.2.1)
          ((S.bundle.coord b z.2.1).symm z.2.2.2)) j)
      (Icc 0 1 ×ˢ operatorPatch S.bundle T.bundle b ×ˢ univ)) ∧
    (∀ t ∈ Icc (0:ℝ) 1, ∀ m ξ, ξ ≠ 0 → Function.Bijective (p.path S T t m ξ))

namespace Spec
def PathPropertiesType := {d : BundleData} → {c : Corners d} → Grid c →
  SumBundle d.D.total c.fourth.total → SumBundle d.H.total d.W.total → Prop
def PathPropertiesValue : PathPropertiesType := @PathProperties

def homotopy : Prop :=
  (∀ (d : BundleData) m l, horizontalProjection d m (basePull d m l) = l) →
  (∀ (d : BundleData) {h w}, LiftedSymbol d h w → ∀ m ξ, ξ ≠ 0 →
    Function.Bijective (w m ξ) ∨
      (fixedHorizontal d h m ξ = h m ξ ∧ Function.Bijective (h m ξ))) →
  (∀ (d : BundleData) {h w}, LiftedSymbol d h w →
    ∀ (q : d.P.Q) (y : d.F) (l : Module.Dual ℝ (Model d.X))
      (v : d.D.total.fiber (d.Z.pair q y)) (b : d.F) (j : Fin d.V.rank),
      d.H.cols b q y (h _ (basePull d _ l) v) j =
      zeroAxis d.α (d.P.π q) l (d.D.cols b q y v j)) →
  ∀ {d : BundleData} {c : Corners d}, ProductCorners.Compatible c →
    ∀ (p : Grid c) (S : SumBundle d.D.total c.fourth.total)
      (T : SumBundle d.H.total d.W.total),
      ProductSumApproximation.SmoothSum S → ProductSumApproximation.SmoothSum T →
      PathProperties p S T
end Spec
end IndexGeometry.GEO12.ProductHomotopy
