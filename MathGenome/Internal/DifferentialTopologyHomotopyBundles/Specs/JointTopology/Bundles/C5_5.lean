import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BStablePrincipal

namespace JointTopology.Bundles.FiniteClassification
open SmoothGrass FiniteSmooth P202Specs.CohomologyPairs

/-- The stratum principle applies to the two fixed-rank results with
one ambient dimension for the whole neighborhood. -/
def classificationType : Prop :=
  SmoothClassify.realType ∧ SmoothClassify.complexType ∧ SmoothClassify.strataType

/-- OrientedBlocks includes the smooth plane maps, ordered positive column
pairs, orthogonality and the equality of their sum with the pulled-back plane. -/
def splittingType : Prop := ∀ (m N : ℕ), 0 < m →
  ∃ (D : Geometry ℝ N (2*m)) (O : OrientedGeometry D)
    (Q : Type) (_ : TopologicalSpace Q), Nonempty (OrientedBlocks O Q)

def injectivityType : Prop := ∀ m : ℕ, 0 < m → ∀ d : ℕ, ∃ N₀ : ℕ,
  ∀ N ≥ N₀, ∀ {D : Geometry ℝ N (2*m)} (O : OrientedGeometry D)
    {Q : Type} [TopologicalSpace Q] (T : OrientedBlocks O Q),
    ∃ h : Continuous T.proj, ∀ q : ℕ, q ≤ d → Function.Injective
      ((ordinaryCohomologyFunctor ℝ ℝ (q : ℤ)).map
        (TopCat.ofHom (ContinuousMap.mk T.proj h)).op)

end JointTopology.Bundles.FiniteClassification
