import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C1_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C2_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HCellApprox
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CWTopology
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models

noncomputable section
open JointGeometry.Spectra.Specs P202.Cellular JointTopology JointTopology.Homotopy
open CategoryTheory HCG HCG.Spec
open KTheoryFoundations.TopologyModelSpec (vertex)
open scoped unitInterval
universe u v
namespace IndexGeometry.TOP05.CellularSpec

def cofibration : Prop := C1_6.Spec.cofibration.{u,v}

def basedExtension : Prop :=
  ∀ (X : BasedSpace.{u}) (C₀ : Spaces.basedCells X) (A : Spaces.pairs X C₀)
    (Y : BasedSpace.{u}), IsCGWH Y →
    letI : CWStructure X := C₀.val
    ∀ (f : BasedMap X Y) (h : C(kProd ↥A.val.carrier I, Y)),
    (∀ a : A.val.carrier, h (forgetK.symm (a, (0 : I))) = f a.val) →
    (∀ t : I, h (forgetK.symm (⟨X.point, A.property⟩, t)) = Y.point) →
    ∃ H : C(kProd X I, Y),
      (∀ x, H (forgetK.symm (x, (0 : I))) = f x) ∧
      (∀ (a : A.val.carrier) (t : I), H (forgetK.symm (a.val,t)) = h (forgetK.symm (a,t))) ∧
      ∀ t : I, H (forgetK.symm (X.point,t)) = Y.point

def relativeCellular : Prop := HCellApproxSpec.relativeCellularApproximation.{u,v}
def compactSubset : Prop := CWTopologySpec.compact.{u}
def relativeApproximation : Prop := C2_2.Spec.relative.{u}
def absoluteApproximation : Prop := C2_2.Spec.absolute.{u}

def basedWhitehead : Prop :=
  ∀ (X Y : BasedSpace.{u}), Spaces.basedCells X → Spaces.basedCells Y →
    ∀ f : BasedMap X Y, HPi.Spec.weakEquivalence f.hom →
    ∃ g : BasedMap Y X,
      (g.hom.comp f.hom).HomotopicRel (ContinuousMap.id X) {X.point} ∧
      (f.hom.comp g.hom).HomotopicRel (ContinuousMap.id Y) {Y.point}

def singularCounit : Prop :=
  (∀ X : TopCat.{u}, Nonempty (CWStructure (SSet.toTop.obj (TopCat.toSSet.obj X))) ∧
    HPi.Spec.weakEquivalence (sSetTopAdj.counit.app X).hom) ∧
  ∀ {X Y : TopCat.{u}} (f : X ⟶ Y),
    SSet.toTop.map (TopCat.toSSet.map f) ≫ sSetTopAdj.counit.app Y =
      sSetTopAdj.counit.app X ≫ f

def basedApproximation : Prop :=
  ∀ X : BasedSpace.{u},
    let W := SSet.toTop.obj (TopCat.toSSet.obj X.space)
    let w : W := vertex (TopCat.toSSetObj₀Equiv.symm X.point)
    let Y := based W w
    IsCGWH Y ∧ Nonempty (Spaces.basedCells Y) ∧
      ∃ f : BasedMap Y X, f.hom = (sSetTopAdj.counit.app X.space).hom ∧
        HPi.Spec.weakEquivalence f.hom

def singularVertexNatural : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : BasedMap X Y),
    SSet.toTop.map (TopCat.toSSet.map (TopCat.ofHom f.hom))
      (vertex (TopCat.toSSetObj₀Equiv.symm X.point)) =
      vertex (TopCat.toSSetObj₀Equiv.symm Y.point)

end IndexGeometry.TOP05.CellularSpec
