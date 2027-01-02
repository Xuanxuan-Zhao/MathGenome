import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.CapSquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Signature
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Chern

noncomputable section
open scoped Manifold ContDiff
open P202Specs.CohomologyPairs
open JointTopology Characteristic P202Specs.SingularChains P202Specs.CupProduct
namespace IndexGeometry.TOP08.CapNumbers
open Geometry CapSpec DualCells
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def tangent (M : Space) : VBundle ℝ M where
  F := SmoothManifolds.ModelData.Euclidean M.dim
  E := TangentSpace M.model (M := M)

/-- The original vector bundle in its vertical realization. At the zero
section the tangent to each disk fibre is the vector space of that fibre. -/
structure Vertical (E : DiskBundle) where
  D : VBundle ℝ Base
  rank : D.rank = 4
  incl : ∀ x, D.E x →ₗ[ℝ] GEO12.Tangent E.A (E.zero x)
  inj : ∀ x, Function.Injective (incl x)
  cont : Continuous fun p : D.Total =>
    (⟨E.zero p.1, incl p.1 p.2⟩ : (tangent E.A).Total)
  vertical : ∀ x v, mfderiv E.A.model 𝓘(ℝ,V) E.π (E.zero x) (incl x v) = 0

abbrev cycles4 (X : Type) [TopologicalSpace X] :=
  (ordinaryCochains ℤ ℤ (TopCat.of X)).cycles 4
abbrev value {X : Type} [TopologicalSpace X] (a : cycles4 X) :=
  cocycleValue ℤ (TopCat.of X) 4 a
abbrev cls {X : Type} [TopologicalSpace X] (a : cycles4 X) :=
  (ordinaryCochains ℤ ℤ (TopCat.of X)).homologyπ 4 a

/-- Coordinates in a real cohomology basis, including the entire Gram form. -/
def Presents {X : Type} [TopologicalSpace X] (c : ZChain X 8)
    (z : C4 X ℤ) (B : LinearMap.BilinForm ℝ ℝ) :=
  closed (realify z) ∧
  (∀ a : C4 X ℝ, closed a → ∃! r : ℝ, exact4 (a - r • realify z)) ∧
  ∀ a b : C4 X ℝ, closed a → closed b → ∀ r t : ℝ,
    exact4 (a - r • realify z) → exact4 (b - t • realify z) → pairing c a b = B r t

def statement : Prop :=
  ∀ (E : DiskBundle) (D : Vertical E) (d : Attachment E)
    (s : ZChain Base 4), fundamental ∅ s →
    ∀ u : C4 E.A ℤ, Thom E u → pull E.zero u s = 1 →
    ∀ (μ : TOP05.ChernSpec.ZRing) (A : Complexification D.D) (b : ℤ),
    (∀ a : cycles4 Base, cls a = pontryaginValue μ A 1 → value a s = b) →
    Nonempty (Gluing d) ∧ ∀ G : Gluing d,
    let i := G.j.comp E.zero
    ∃ (c : ZChain G.X 8) (z : C4 G.X ℤ) (B : LinearMap.BilinForm ℝ ℝ),
      fundamental ∅ c ∧ closed z ∧ exact4 (pull i z - pull E.zero u) ∧
      (∃ w : ZChain G.X 5, cap4 z c - push i s = boundary ℤ ℤ (TopCat.of G.X) 4 w) ∧
      Presents c z B ∧ signature B = 1 ∧
      ∀ T : Complexification (tangent G.X),
        ∃ a : cycles4 G.X, cls a = pontryaginValue μ T 1 ∧
          exact4 (value a - b • z) ∧ pairing c (value a) (value a) = b^2
end IndexGeometry.TOP08.CapNumbers
