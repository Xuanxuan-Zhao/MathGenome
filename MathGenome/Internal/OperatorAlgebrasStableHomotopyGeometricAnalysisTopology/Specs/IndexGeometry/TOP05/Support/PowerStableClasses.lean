import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.PowerAssembly

open JointGeometry.CWReplacement.Specs P202.Cellular
universe v
namespace IndexGeometry.TOP05.PowerSpec

def stableGeneration : Prop :=
  ∀ (f : Assembly (sphere 0)), IsAssembly f →
  ∀ (A : Type v) [TopologicalSpace A] [CWStructure A] [Finite (Σ n, Cell A n)]
    (y : C(A,L)), ∃ (a b : C(A,M)) (z : C(A,L)),
      (∀ x, asPath (z x) = (asPath (y x)).trans (asPath (f (b x)))) ∧
      z.Homotopic (f.hom.comp a)

def stableEquality : Prop :=
  ∀ (f : Assembly (sphere 0)), IsAssembly f →
  ∀ (A : Type v) [TopologicalSpace A] [CWStructure A] [Finite (Σ n, Cell A n)]
    (a b : C(A,M)), (f.hom.comp a).Homotopic (f.hom.comp b) →
    ∃ c r s : C(A,M), r.Homotopic s ∧
      (∀ x, atLabel (X := sphere 0) (r x) true =
        (atLabel (X := sphere 0) (a x) true).map (block 0) ⊔
        (atLabel (X := sphere 0) (c x) true).map (block 1)) ∧
      (∀ x, atLabel (X := sphere 0) (s x) true =
        (atLabel (X := sphere 0) (b x) true).map (block 0) ⊔
        (atLabel (X := sphere 0) (c x) true).map (block 1))

end IndexGeometry.TOP05.PowerSpec
