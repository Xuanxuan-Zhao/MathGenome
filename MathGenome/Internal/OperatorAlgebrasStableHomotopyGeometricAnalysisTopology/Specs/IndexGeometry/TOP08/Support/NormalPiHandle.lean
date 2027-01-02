import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalPi
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RelativeCore

noncomputable section
namespace IndexGeometry.TOP08.NormalPiHandleSpec
open NormalSpec PDSpec NormalPiSpec Surgery

def disk {p : ℕ} (x : CoreSpec.Disk (p+1)) : D p :=
  ⟨x.val, mem_closedBall_zero_iff.mp x.property⟩

def realizeMoveType : Prop :=
  ∀ {X : TopCat.{0}} {Y : Set X} {n : ℕ} {z : H Y n} {ξ : Oriented X}
    (L : Level z ξ), 5 ≤ n → ∀ p : ℕ, p = 0 ∨ p = 1 →
    ∀ c : CoreSpec.ClassData L.R (p+1),
    ∃ (K : Level z ξ) (h : Move p L K)
      (F : C(unitInterval × S p,L.R.M)) (G : C(unitInterval × CoreSpec.Disk (p+1),X)),
      (∀ x, F (0,x) = c.e x) ∧ (∀ x, F (1,x) = core h.a x) ∧
      (∀ x, G (0,x) = c.g x) ∧
      (∀ x, G (1,x) = h.ext.g (disk x,center h.r)) ∧
      ∀ t x, G (t,CoreSpec.rim x) = L.R.f (F (t,x))

end IndexGeometry.TOP08.NormalPiHandleSpec
