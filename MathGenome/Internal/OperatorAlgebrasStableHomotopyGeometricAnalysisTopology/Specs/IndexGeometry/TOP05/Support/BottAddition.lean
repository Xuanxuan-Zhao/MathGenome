import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottSpace

namespace IndexGeometry.TOP05.BottAdditionSpec
open BottSpaceSpec ThomTowerSpec
open scoped unitInterval

def addition : Prop := Premises (∀ (B : BU) (F : BottMaps B)
    (sum : C(B.Space × B.Space,B.Space))
    (mul : ∀ k : ℕ, C(Loops k × Loops k,Loops k)),
    (∀ k a b, Product a b (mul k (a,b))) →
    ∀ H : ∀ k : ℕ, C(I × Loops k × Loops k,B.Space),
    (∀ k a b, H k (0,a,b) = sum (F.map k a,F.map k b) ∧
      H k (1,a,b) = F.map k (mul k (a,b))) →
    ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
      (f g : C(Y,B.Space)) a b, Classifies B a f → Classifies B b g →
      Classifies B (a+b) ⟨fun y => sum (f y,g y),sum.continuous.comp
        (f.continuous.prodMk g.continuous)⟩)

end IndexGeometry.TOP05.BottAdditionSpec
