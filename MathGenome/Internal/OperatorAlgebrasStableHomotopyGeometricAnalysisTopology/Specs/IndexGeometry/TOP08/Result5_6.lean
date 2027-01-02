import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Signature
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology

noncomputable section
open CategoryTheory P202Specs.LocalOrientation P202Specs.SingularChains
open P202Specs.CupProduct P202Specs.CompactOrientation
namespace IndexGeometry.TOP08.OrientedSignature
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Write 4m as a sum to match the grading of the singular cup product. -/
abbrev dim (m : ℕ) := 2*m + 2*m

variable {m : ℕ} {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {A : Manifold (dim m) X}

def fundamental (o : Orientation ℝ A) :
    homology ℝ ℝ (TopCat.of X) (dim m : ℤ) :=
  (P202.CompactOrientation.ordinaryFundamentalClass ℝ (dim m) X A o
    isCompact_univ).2.exists.choose

def evaluate (o : Orientation ℝ A) : H ℝ (TopCat.of X) (dim m) →ₗ[ℝ] ℝ :=
  (P202Specs.UniversalCoefficientsCohomology.evaluation ℝ ℝ
    (ordinaryComplex ℝ ℝ (TopCat.of X)) (dim m : ℤ)).flip (fundamental o)

def form (o : Orientation ℝ A) : LinearMap.BilinForm ℝ (H ℝ (TopCat.of X) (2*m)) where
  toFun a := (evaluate o).comp (P202.CupProduct.hCup ℝ (TopCat.of X) (2*m) (2*m) a)
  map_add' a b := by ext c; simp; exact map_add (evaluate o) _ _
  map_smul' r a := by ext c; simp

namespace Expected
def symmetric : Prop :=
  ∀ (m : ℕ) (X : Type u) [TopologicalSpace X] [CompactSpace X]
    (A : Manifold (dim m) X) (o : Orientation ℝ A), (form o).IsSymm

def invariant : Prop :=
  ∀ (m : ℕ) (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    (A : Manifold (dim m) X) (B : Manifold (dim m) Y)
    (o : Orientation ℝ A) (p : Orientation ℝ B)
    [FiniteDimensional ℝ (H ℝ (TopCat.of X) (2*m))]
    (f : TopCat.of Y ⟶ TopCat.of X) (g : TopCat.of X ⟶ TopCat.of Y),
    TopCat.Homotopy (f ≫ g) (𝟙 _) → TopCat.Homotopy (g ≫ f) (𝟙 _) →
    (homologyFunctor ℝ ℝ (dim m : ℤ)).map f (fundamental p) = fundamental o →
    signature (form o) = signature (form p)

def reversal : Prop :=
  ∀ (m : ℕ) (X : Type u) [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (A : Manifold (dim m) X) (o : Orientation ℝ A)
    [FiniteDimensional ℝ (H ℝ (TopCat.of X) (2*m))],
    ∃ p : Orientation ℝ A, (∀ x, p.val x = -o.val x) ∧
      signature (form p) = -signature (form o)
end Expected
end IndexGeometry.TOP08.OrientedSignature
