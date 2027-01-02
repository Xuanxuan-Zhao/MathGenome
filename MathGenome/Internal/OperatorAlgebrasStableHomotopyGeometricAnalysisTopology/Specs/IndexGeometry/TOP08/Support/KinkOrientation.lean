import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KinkEvaluation

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP08.EvenKinkDegree
open GEO12 NormalMapSpec MiddleSpec EvenNormalTransition EvenIsolatedKink
open JointTopology Transport Obstruction P202Specs.SpheresDisks
open IndexGeometry.TOP08.EvenKinkDegree.Localization
set_option maxHeartbeats 1600000

def Spec.orientation : Prop :=
  ∀ {m : ℕ} (hk : 4 ≤ m+1), Even (m+1) →
  ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*(m+1)) A) (S : Sphere (m+1)) (n : ℕ)
    (a : Fin n → Core S.P R.M Z R.f), Position S.P R.M (fun j => (a j).u) →
    ∀ (i : Fin n) (P : Presentation R S (a i) (Nat.le_trans (by decide : 3 ≤ 4) hk))
      (p : sphere m) (L : Patch (m+1) S.P R.M (fun j => (a j).u) i),
    ∀ b : EulerOb.diskH (m+1), EulerOb.Positive b →
    ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ (D : Patch.Result a L (s : ℝ))
      (B : Presentation R S D.b (Nat.le_trans (by decide : 3 ≤ 4) hk)),
    ∀ F G δ, Compatible P D B b F G δ →
    ∀ x ∈ zeroSet (m+1), ∀ (hx : x ∈ Kink.disk (m+1))
      (hd : Kink.basisDet (patchMap D) x ≠ 0),
      (G ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ chartFiber D B x hx hd) b) : ℝ) =
        (τ : ℝ) * Real.sign (Kink.basisDet (patchMap D) x)

end IndexGeometry.TOP08.EvenKinkDegree
