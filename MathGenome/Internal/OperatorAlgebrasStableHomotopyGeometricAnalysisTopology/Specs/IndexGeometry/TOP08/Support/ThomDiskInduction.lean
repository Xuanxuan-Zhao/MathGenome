import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.ThomFamilies

open CategoryTheory
namespace IndexGeometry.TOP08.ThomDiskInduction
universe u

def On {X : TopCat.{u}} (G : Over X → Prop) (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∀ h : TopCat.of Y ⟶ X, G (Over.mk h)

def Conditions {X : TopCat.{u}} (G : Over X → Prop) : Prop :=
  (∀ Y : TopCat.{u}, IsEmpty Y → On G Y) ∧
  On G ThomFamily.pt.{u} ∧
  (∀ (Y Z : TopCat.{u}) (h : Y ⟶ X) (e : ContinuousMap.HomotopyEquiv Z Y),
    G (Over.mk (TopCat.ofHom e.toFun ≫ h)) → G (Over.mk h)) ∧
  ∀ (Y : TopCat.{u}) (h : Y ⟶ X) (U V : Set Y),
    IsOpen U → IsOpen V → U ∪ V = Set.univ →
    let R := fun W : Set Y => G (Over.mk (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(W,Y)) ≫ h))
    R U → R V → R (U ∩ V) → G (Over.mk h)

def diskInductionSpec : Prop :=
  ∀ (X : TopCat.{u}) (G : Over X → Prop), Conditions G →
    ∀ Y : TopCat.{u}, ThomFamily.FiniteCW Y → On G Y

end IndexGeometry.TOP08.ThomDiskInduction
