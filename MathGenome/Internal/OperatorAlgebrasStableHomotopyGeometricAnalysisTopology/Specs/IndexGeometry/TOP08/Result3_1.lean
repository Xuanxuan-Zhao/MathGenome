import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.DeckChains
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_4
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_1

noncomputable section
namespace IndexGeometry.TOP08.SimpleSpec

open P202.Cellular P202Specs.Topology P202.Topology.MappingCylinder
open JointTopology.Homotopy HCover.Spec
open KTheoryFoundations.EquivariantPrismChainsSpec KTheoryFoundations.RelativeObstructionStages
open DeckSpec
universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [CWStructure X]

/-- Read the lifted relative differential in the enumerated oriented basis.
Negative degrees are empty. The signs compare individual orientations to
the disk generators in the frame. -/
def Presents (A : Subcomplex X) (p : C(X,Y)) (b : Y)
    (D : BasedComplex (Pi1 Y b)) : Prop :=
  (∀ i, i < 0 → D.r i = 0) ∧
  ∃ (ω : ∀ n, DiskOrientation.{u} n) (l : Choices p b A)
    (_ : CWStructure (DeckSpec.Space p b)) (F : Frame p b A ω l)
    (e : ∀ n : ℕ, Fin (D.r n) ≃ RelCell A n)
    (s : ∀ n : ℕ, Fin (D.r n) → ℤˣ),
    ∀ (n : ℕ) (i : Fin (D.r (n+1))) (j : Fin (D.r n)),
      D.d n (Pi.single i 1) j =
        (↑((s n j)⁻¹) : ℤ) •
          F.diff n (Finsupp.single (e (n+1) i) (↑(s (n+1) i) • (1 : groupRing b))) (e n j)

abbrev RelativeType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X], Subcomplex X → C(X,Y) → (b : Y) → Wh (Pi1 Y b) → Prop

/-- Graph of relative torsion with coefficients pulled back from Y. -/
def relative : RelativeType.{u} := fun A p b τ =>
  ∃ (D : BasedComplex (Pi1 _ b)) (_ : Presents A p b D)
    (L : D.Split) (P : BasedComplex.Presentation L), BasedComplex.value L P = τ

variable [CWStructure Y]
abbrev TorsionType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y], C(X,Y) → (b : Y) → Wh (Pi1 Y b) → Prop

/-- On a connected component take a cellular representative of the
equivalence and pull back the target universal cover along the retraction. -/
def torsion : TorsionType.{u} := fun {X Y} _ _ _ _ f b =>
  fun τ => Finite (Σ n, Cell X n) ∧ Finite (Σ n, Cell Y n) ∧
    ConnectedSpace X ∧ ConnectedSpace Y ∧
    (∃ h : ContinuousMap.HomotopyEquiv X Y, h.toFun = f) ∧
    ∃ (g : C(X,Y)) (hg : IsCellular g), f.Homotopic g ∧
      letI := Cells.cwStructure g hg
      relative (bottomSubcomplex g hg) (retract g) b τ

abbrev SimpleType := ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y], C(X,Y) → Prop

/-- Test one basepoint per target component. The source component is
its full inverse image. The empty equivalence has no components to test. -/
def simple : SimpleType.{u} := fun {X Y} _ _ _ _ f =>
  Finite (Σ n, Cell X n) ∧ Finite (Σ n, Cell Y n) ∧
  (∃ h : ContinuousMap.HomotopyEquiv X Y, h.toFun = f) ∧
  ∀ y : Y, ∃ (A : Subcomplex X) (B : Subcomplex Y),
    B.carrier = connectedComponent y ∧ A.carrier = f ⁻¹' B.carrier ∧
    letI := subcomplexCWStructure A
    letI := subcomplexCWStructure B
    ∃ (g : C(A,B)) (b : B), (∀ a, (g a).val = f a.val) ∧ torsion g b 0

open Structures

/-- The chosen finite CW pair on the manifold itself. Its open cells
are exactly the images of the relative interiors of the simplices.
Take S empty for the absolute simple type. -/
structure SmoothPair (M : Geometry.Space) (S : Set M) where
  compact : CompactSpace M
  V : Type
  K : Structures.Complex V
  finite : K.faces.Finite
  h : Triangulation K M
  smooth : SmoothTriangulation (patches M.presentation.smoothStructure.val) K h
  cw : CWStructure M
  cells : letI := cw
          ∀ n, Cell M n ≃ {s : Finset V // s ∈ K.faces ∧ s.card = n+1}
  interiors : letI := cw
              ∀ n c, openCell M n c =
                {x | (h.symm x).val ∈ faceSet (cells n c).val ∧
                  ∀ v ∈ (cells n c).val, 0 < (h.symm x).val v}
  sub : letI := cw
        Subcomplex M
  carrier : letI := cw
            sub.carrier = S

abbrev PairType := (M : Geometry.Space) → Set M → Type 1
def pair : PairType := SmoothPair

abbrev SmoothSimpleType := ∀ {M N : Geometry.Space},
  SmoothPair M ∅ → SmoothPair N ∅ → C(M,N) → Prop

def smoothSimple : SmoothSimpleType := fun P Q f =>
  letI := P.cw
  letI := Q.cw
  simple f

end IndexGeometry.TOP08.SimpleSpec
