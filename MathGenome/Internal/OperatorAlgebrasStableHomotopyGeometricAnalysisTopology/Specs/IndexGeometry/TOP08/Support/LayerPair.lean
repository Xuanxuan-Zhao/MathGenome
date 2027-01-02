import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerLiftedRows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerPosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BeltCancellation

noncomputable section
namespace IndexGeometry.TOP08.LayerPair
open JointTopology HandleData MorseData Crossing SideMorse TestSphere LayerRows LayerPosition Set
open JointTopology.Surgery.SDeckAction.Spec

variable {d q r k i j : ℕ} {R : Region.{0} d} {J : Height R} {b : ℝ}

/-- Parametrized comparison, allowing dimension indices equal only propositionally. -/
def Represents (D : Model J b) (A : Belt.Sphere D.M k) (T : Sheet R (i+1) j) : Prop :=
  ∃ e : A.domain ≃ₜ HandleData.Sphere (i+1),
    (∀ z, matchesAt (charts A.domain.presentation) (ambient Subtype.val) e z) ∧
    ∀ x, D.inc (A.incl x) = axis T (e x)

def Hits (W : Window J q (r+1)) (T : Sheet R (q+1) (r+1)) :=
  range (axis T) ∩ ⋃ G ∈ W.faces, range (axis G)

def pairType : Prop :=
  ∀ {d q r : ℕ} {R : Region.{0} d} {J : Height R} (W : Window J q (r+1)),
    6 ≤ d+1 → 2 ≤ q → q+4 ≤ d+1 → q+(r+2) = d+1 →
    ConnectedEnds R → IncomingIso R → ∀ F ∈ W.faces,
    ∀ {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] (p : E → R.W.X),
    regularCover p → ∀ T : Sheet R (q+1) (r+1), Marked J W.b T →
    Disjoint (range (axis T)) (Axes W) →
    (∀ G ∈ W.faces, Regular G T) →
    (∀ U ∈ W.nextFeet, ∀ G ∈ W.faces, Regular G U) →
    ∀ z : Classes p W, AxisClass p W T z → Meridian p W F z →
    ∀ (D : Model J W.b) {M : GEO12.Manifold} [ConnectedSpace M]
      (P : Belt.Passage M D.M R.W.X q W.n),
    Belt.IsoOnLoops P.incoming → P.upper = D.inc →
    ∀ l : Fin W.n ≃ ↥W.faces, (∀ i, Represents D (P.belts i) (l i).val) →
    ∀ A : Belt.Sphere D.M q, Represents D A T →
    ∀ (others : Fin W.m → Belt.Sphere D.M q) (u : Fin W.m ≃ ↥W.nextFeet),
    (∀ j, Represents D (others j) (u j).val) →
    (Hits W T).Finite ∧
    ((Cross F T ∧ ∀ G ∈ W.faces, G ≠ F → Disjoint (range (axis G)) (range (axis T))) ∨
      ∃ i x y, x ≠ y ∧ x ∈ range A.incl ∩ range (P.belts i).incl ∧
        y ∈ range A.incl ∩ range (P.belts i).incl ∧
        Belt.SameLabel P.upper A (P.belts i) x y ∧
        Belt.Removal A (P.belts i)
          (Belt.unionOf others ∪ ⋃ j, ⋃ (_ : j ≠ i), range (P.belts j).incl) x y)

end IndexGeometry.TOP08.LayerPair
