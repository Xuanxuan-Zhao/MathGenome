import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HSerreCoBasis
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HAttachBoundary

noncomputable section
open P202.Cellular P202Specs.Topology JointTopology.CellQuotients
namespace JointTopology.Homotopy.HSerreCoBoundary
open HCover.Spec HCellularCover HSerreCoBasis HAttachBoundary
universe u

def Expected.formula : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [CWStructure X] [ConnectedSpace X]
    {A : Subcomplex X} {x : X} [CWStructure (Total x)]
    {η : Generators} {D : Lifted A x} (B : LiftBasis η D), A.carrier = ∅ →
    ∀ (p : ℕ) (c : Index A (p+1)) (g : Pi1 X x) {n : ℕ}
      (N : Normalization c.val n) (w : Fin n → ℤ),
    Signs N (η (p+1)) (fun _ => η p) w → Lifts N →
    ∃ (h : ∀ i, N.c i ∉ A.cells p) (k : Fin n → Pi1 X x),
      (∀ i, centerPath D p ⟨N.c i,h i⟩ (k i) =
        (centerPath D (p+1) c g).trans (Path.Homotopic.Quotient.mk (route N i))) ∧
      CellChains.boundary D.sub ℤ ℤ p (B.b (p+1) (D.label (p+1) (c,g))) =
        ∑ i, w i • B.b p (D.label p (⟨N.c i,h i⟩, k i))

end JointTopology.Homotopy.HSerreCoBoundary
