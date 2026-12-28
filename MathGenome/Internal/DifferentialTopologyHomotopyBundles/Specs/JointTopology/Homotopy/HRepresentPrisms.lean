import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRepresentCells

noncomputable section
universe u v
open CategoryTheory P202.Cellular
open JointTopology.CellQuotients JointTopology.CellChains
namespace JointTopology.Homotopy.HRepresentPrisms.Spec
open HUniversal.Spec HRepresentCells.Spec
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [CWStructure X] [CWStructure Y] {A : Type v} [AddCommGroup A]
  {r : ℕ} {y : Y} {L : Subcomplex X}

/-- Relative to the vertex. In degree zero this omits precisely the
basepoint coordinate, or equivalently sets its track to zero. -/
def coboundary (b : Data L A r) : Data L A (r+1) :=
  b.comp (CellChains.boundary L ℤ ℤ r).hom

/-- Evaluation on the cellular boundary of a disk-first prism, with
the interval going from the first end to the second. -/
def prism (b : Data L A r) (c₀ c₁ : Data L A (r+1)) : Data L A (r+1) :=
  coboundary b + ((-1 : ℤ) ^ (r+1)) • (c₁ - c₀)

def test (x : X) (L : Subcomplex X) (a : cohom A r y) : Prop :=
  ∀ (f g : C(X,Y)) (p q : PartialMap L (r+1) y),
    extendsMap p f → extendsMap q g →
    (Nonempty (f.HomotopyRel g {x}) ↔
      ∃ b : Data L A r, read a q - read a p = coboundary b) ∧
    (Nonempty (f.HomotopyRel g {x}) ↔
      ∃ b : Data L A r, prism b (read a p) (read a q) = 0)

/-- Keep the cochain test and the extension and pullback results for
the same universal class and the same normalized Hurewicz family. -/
def representPrisms : Prop :=
  ∃ h : Hure.{u}, normalized h ∧
    ∀ (A : Type v) [AddCommGroup A] (r : ℕ) (Y : Type u) [TopologicalSpace Y]
      [CWStructure Y] (M : Model A r Y), HEM.Spec.sparse M →
      PathConnectedSpace Y ∧ ∃ a : cohom A r M.point, realizes h M a ∧
      ∀ (X : Type u) [TopologicalSpace X] [CWStructure X] (x : X), x ∈ skeleton X 0 →
        (∃ L : Subcomplex X, L.carrier = {x}) ∧
        ∀ L : Subcomplex X, L.carrier = {x} → statement x L M a ∧ test x L a
end JointTopology.Homotopy.HRepresentPrisms.Spec
