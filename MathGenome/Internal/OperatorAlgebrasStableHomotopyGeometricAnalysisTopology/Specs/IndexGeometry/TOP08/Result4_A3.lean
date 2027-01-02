import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedCollapse
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedZero

noncomputable section
open IndexGeometry.TOP05 P202.Cellular
namespace IndexGeometry.TOP08.NormalThomSpec
open NormalSpec NormalMapSpec FixedCollapseSpec
variable {X : TopCat.{0}} {A : Oriented X} {n : ℕ}

/-- The disk quotient coordinates of a based map in the compactified total space.
Use the cofinal even normal ranks of the two upstream constructions. -/
def Coordinates (s : Stage n A) (D : FixedZeroSpec.Stage n A)
    (f : FixedZeroSpec.Map D) : Prop :=
  ∃ hd : s.d = FixedZeroSpec.dim D, ∃ hj : s.j = D.j,
    ∀ x, CollapseSpec.Geometry.radialClass (FixedZeroSpec.B D) D.g
      ((show MapAt A (FixedZeroSpec.dim D) D.j from hd ▸ hj ▸ s.map) x) = f.val x

def correspondenceType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X] [Finite (Σ k, Cell X k)]
    (n : ℕ) (A : Oriented X) (r : ℕ), (∀ x, A.bundle.rank x = r) →
    ∃ e : FixedClasses n A ≃ Stable n A,
      (∀ (R : FixedClosed n A) s, Represents R.val s →
        e (Quotient.mk _ R) = stable s) ∧
      (∀ s : Stage n A, ∃ D f, Coordinates s D f) ∧
      ∀ s D f, Coordinates (n := n) (A := A) s D f →
        ∀ g R H, FixedZeroSpec.BasedPath D f g H → FixedZeroSpec.Regular g R →
          e.symm (stable s) = Quotient.mk _ R

/-- Include the homological formula and the two relative constructions with
their precise end markings, product models and stabilization indices. -/
def normalThomType : Prop :=
  correspondenceType ∧ constructionType ∧ imageType ∧ bordismType ∧
    FixedZeroSpec.recoveryType ∧ FixedZeroSpec.linearizationType ∧
    FixedZeroSpec.inverseType ∧ FixedZeroSpec.relativeType

end IndexGeometry.TOP08.NormalThomSpec
