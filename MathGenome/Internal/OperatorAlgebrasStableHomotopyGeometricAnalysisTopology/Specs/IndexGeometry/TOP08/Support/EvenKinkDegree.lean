import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenNormalTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.EvenIsolatedKink

noncomputable section
namespace IndexGeometry.TOP08.EvenKinkDegree
open GEO12 NormalMapSpec MiddleSpec EvenNormalTransition EvenIsolatedKink
open P202Specs.SpheresDisks
set_option maxHeartbeats 1600000

def Spec.compare : Prop :=
  ∀ {m : ℕ} (hk : 4 ≤ m+1), Even (m+1) →
  ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*(m+1)) A) (S : Sphere (m+1)) (n : ℕ)
    (a : Fin n → Core S.P R.M Z R.f), Position S.P R.M (fun j => (a j).u) →
    ∀ (i : Fin n) (P : Presentation R S (a i) (Nat.le_trans (by decide : 3 ≤ 4) hk))
      (p : sphere m) (L : Patch (m+1) S.P R.M (fun j => (a j).u) i),
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ s : ℤ, (s = 1 ∨ s = -1) →
      ∀ D : Patch.Result a L (s : ℝ),
      ∃ Q : Presentation R S D.b (Nat.le_trans (by decide : 3 ≤ 4) hk),
        |Q.euler p| = |P.euler p + ε * 2 * s|

end IndexGeometry.TOP08.EvenKinkDegree
