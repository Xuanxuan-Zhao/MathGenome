import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chains

namespace IndexGeometry.TOP08.LiftedTestSpec
open P202.Cellular P202Specs.Topology
universe u

/-- A comparison from a CW pair, giving homotopy equivalences on both spaces. -/
def cwPairType {W : Type u} [TopologicalSpace W] (M : Set W) : Prop :=
  ∃ (X : Type u) (_ : TopologicalSpace X) (_ : CWStructure X) (B : Subcomplex X)
    (f : ContinuousMap.HomotopyEquiv X W) (g : ContinuousMap.HomotopyEquiv B.carrier M),
    ∀ x : B.carrier, (g x).val = f x.val

/-- TOP-08, Lemma 2.8. The test uses the entire preimage in any universal cover. -/
def statement : Prop :=
  ∀ {W : Type u} [TopologicalSpace W] [PathConnectedSpace W]
    (M : Set W) [PathConnectedSpace M], cwPairType M →
    ∀ a : M, let i : PointedMap M W a a.val := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
    Function.Bijective i.induced →
    ∀ {E : Type u} [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → W),
    Covering p → (HasHomotopyInverse i.map ↔
      ∀ n : ℤ, Subsingleton (TOP05.Chains.relativeHomology ⟨TopCat.of E,p ⁻¹' M⟩ ℤ n))

end IndexGeometry.TOP08.LiftedTestSpec
