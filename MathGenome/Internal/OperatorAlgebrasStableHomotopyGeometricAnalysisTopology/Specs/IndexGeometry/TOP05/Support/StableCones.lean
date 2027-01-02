import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LevelModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Shift
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact

noncomputable section
open CategoryTheory CategoryTheory.Limits Topology Set
open scoped unitInterval
open JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open JointGeometry.SpaceCofibers.Specs (HasBasedInverse)
namespace IndexGeometry.TOP05.StableConesSpec
universe u
open private mappingCone_isCG from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra

def reflection {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) :=
  spectrumReflectionMap (mappingCofiber f.hom)
    (fun n => mappingCone_isCG (f.hom.level n) (E.property n).1 (F.property n).1)

def sequence (hs : JointGeometry.StableExcision.Specs.Expected.stableSuspensionComparison.{u})
    {E F : ConvenientSpectrum.{u}} (f : E ⟶ F) : Prop :=
  IsIso (reflection f) ∧ ∀ j : ℤ,
    let δ := stablePiMap (convenientBoundary f).hom (j+1) ≫ (hs.choose E.obj j).inv
    Function.Exact (stablePiMap f.hom (j+1))
      (stablePiMap (convenientCofiberInclusion f).hom (j+1)) ∧
    Function.Exact (stablePiMap (convenientCofiberInclusion f).hom (j+1)) δ ∧
    Function.Exact δ (stablePiMap f.hom j)

def exactness : Prop :=
  ∃ hs : JointGeometry.StableExcision.Specs.Expected.stableSuspensionComparison.{u},
    (∀ {E F : ConvenientSpectrum.{u}} (f : E ⟶ F), sequence hs f) ∧
    ∀ {E F : OrthogonalSpec.OrthogonalSpectrum.{u}} (f : E ⟶ F),
      sequence hs (OrthogonalSpec.restriction.map f)

def hep {X Y : BasedSpace.{u}} (f : BasedMap X Y) : Prop :=
  ∀ Z : BasedSpace.{u}, IsCGWH Z → ∀ (g : BasedMap Y Z) (h : C(I × X,Z)),
    (∀ x, h (0,x) = g (f x)) → (∀ t, h (t,X.point) = Z.point) →
    ∃ H : C(I × Y,Z), (∀ y, H (0,y) = g y) ∧ ∀ t x, H (t,f x) = h (t,x)

def quotientSpace {X Y : BasedSpace.{u}} (f : BasedMap X Y) :=
  based (Quot (collapseRel (range f.hom))) (Quot.mk _ Y.point)

/-- Levelwise comparison to the strict cofiber. -/
def comparison : Prop :=
  ∀ {X Y : BasedSpace.{u}} (f : BasedMap X Y), IsCGWH X → IsCGWH Y → hep f →
    ∃ q : BasedMap (mappingCone f) (quotientSpace f),
      (∀ y, q (coneInclusion f y) = Quot.mk _ y) ∧
      (∀ t x, q (coneCylinder f (t,x)) = (quotientSpace f).point) ∧ HasBasedInverse q

/-- Relative cell filtration at a level. The pieces are the original space and
open cells. Each belongs to some stage. The weak topology is tested on finite
unions of pieces (these include the finite relative subcomplexes). -/
structure CellUnion {J : Type u} [Preorder J] {D : J ⥤ ConvenientSpectrum.{u}}
    (c : Cocone D) (n : ℕ) where
  embedding : ∀ i, IsEmbedding ((c.ι.app i).hom.level n).hom
  labels : Type u
  cell : c.pt.obj.stage n → labels
  bounded : ∀ p, ∃ i, cell ⁻¹' {p} ⊆ range ((c.ι.app i).hom.level n).hom
  weak : ∀ s : Set (c.pt.obj.stage n),
    (∀ a : Set labels, a.Finite → IsClosed ((↑) ⁻¹' s : Set (cell ⁻¹' a))) → IsClosed s

/-- Element criterion for the canonical filtered colimit map to be an isomorphism. -/
def unions : Prop :=
  ∀ {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (D : J ⥤ ConvenientSpectrum.{u}) (c : Cocone D),
    (∀ n, Nonempty (CellUnion c n)) → ∀ j : ℤ,
    (∀ x : stablePi c.pt.obj j, ∃ i, ∃ y : stablePi (D.obj i).obj j,
      stablePiMap (c.ι.app i).hom j y = x) ∧
    ∀ i (x : stablePi (D.obj i).obj j), stablePiMap (c.ι.app i).hom j x = 0 →
      ∃ k, ∃ h : i ≤ k, stablePiMap (D.map (homOfLE h)).hom j x = 0
end IndexGeometry.TOP05.StableConesSpec
