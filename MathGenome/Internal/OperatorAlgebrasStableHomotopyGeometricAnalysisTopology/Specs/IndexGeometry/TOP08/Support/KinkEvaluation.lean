import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.KinkLocalization

noncomputable section
open CategoryTheory
namespace IndexGeometry.TOP08.EvenKinkDegree
open GEO12 NormalMapSpec MiddleSpec EvenNormalTransition EvenIsolatedKink
open JointTopology Transport Obstruction P202Specs.SpheresDisks
open IndexGeometry.TOP08.EvenKinkDegree.Localization
set_option maxHeartbeats 1600000

def Compatible {m : ℕ} {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    {R : Representative (2*(m+1)) A} {S : Sphere (m+1)} {n : ℕ}
    {a : Fin n → Core S.P R.M Z R.f} {i : Fin n}
    {L : Patch (m+1) S.P R.M (fun j => (a j).u) i} {s : ℝ}
    {hk : 3 ≤ m+1} (P : Presentation R S (a i) hk)
    (D : Patch.Result a L s) (B : Presentation R S D.b hk)
    (b : EulerOb.diskH (m+1))
    (F : (H (m+1)).obj (normalPair R S (a i)) →+ ℤ)
    (G : (H (m+1)).obj (normalPair R S D.b) →+ ℤ) (δ : ℤ) : Prop :=
  (δ = 1 ∨ δ = -1) ∧
  (∀ t, F ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber P t) b) = 1) ∧
  (∀ t, G ((H (m+1)).map (DiskSpec.intoLocal (m+1) ≫ fiber B t) b) = δ) ∧
  ∀ w, F ((H (m+1)).map (oldInclusion D) w) = G ((H (m+1)).map (newInclusion D) w)

def Spec.evaluation : Prop :=
  ∀ {m : ℕ} (hk : 4 ≤ m+1), Even (m+1) →
  ∀ {Z : TopCat.{0}} {A : NormalSpec.Oriented Z}
    (R : Representative (2*(m+1)) A) (S : Sphere (m+1)) (n : ℕ)
    (a : Fin n → Core S.P R.M Z R.f), Position S.P R.M (fun j => (a j).u) →
    ∀ (i : Fin n) (P : Presentation R S (a i) (Nat.le_trans (by decide : 3 ≤ 4) hk))
      (p : sphere m) (L : Patch (m+1) S.P R.M (fun j => (a j).u) i),
    ∀ b : EulerOb.diskH (m+1), EulerOb.Positive b →
    ∀ s : ℤ, (s = 1 ∨ s = -1) → ∀ (D : Patch.Result a L (s : ℝ))
      (B : Presentation R S D.b (Nat.le_trans (by decide : 3 ≤ 4) hk)),
    ∃ F G δ, Compatible P D B b F G δ

end IndexGeometry.TOP08.EvenKinkDegree
