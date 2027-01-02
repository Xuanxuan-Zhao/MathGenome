import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Character
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section
open JointTopology Characteristic ProjectiveFormula P202Specs.CupProduct
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.RationalCharacterSpec
open ChernSpec Products ProductSpec PeriodicSpec PeriodicTheory BundleKSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CharacterSpec

/-- In degree q the reduced ordinary summand of dimension n carries
t^((n-q)/2). Range imposes parity and reduction on the direct sum. -/
def Comparison (ν : QRing) (ch : Family) : Prop :=
  ∀ (q : ℤ) (X : B) (h : Nice X) (k : FiniteBased X),
    ∃ F : TensorProduct ℤ ℚ (PeriodicTheory.H q X) →+ Q X,
      (∀ z, F (TensorProduct.tmul ℤ (1 : ℚ) z) = ch q X h k z) ∧
      Function.Injective F ∧ ∀ y, y ∈ Set.range F ↔ Range ν X q y

def result : Prop :=
  ∃ (μ : ZRing) (ν : QRing), ∃ t b c p s a u ch,
    TensorRing t ∧ Extension t b c p s ∧ Pairs p s ∧ Spheres b ∧ Realized t ∧ Periodic c p s ∧
    AbsoluteLaws μ ν t a ∧ Stable ν a u c p s ch ∧ Comparison ν ch ∧
    ∃ (h : PairNice) (e : Compare.{0}) (r : ProductSpec.Pull.{0}) (m : Product.{0}) (d : Internal) (w : Exterior),
      Laws m r ∧ Graded e r m t ∧ PairMaps p h e r ∧ Coefficients c h d ∧
      Multiplicative ν ch h d w ∧
      (∀ P Q' q v i j (l : Valid q i) (k : Valid v j) (o : Valid (q+v) (i+j)) x y,
        w P Q' q v (c _ (h P) q i l x) (c _ (h Q') v j k y) =
          c _ (h (prod P Q')) _ _ o (Products.ext e r m P Q' i j x y)) ∧
      ∀ P q v i j (l : Valid q i) (k : Valid v j) (o : Valid (q+v) (i+j)) x y,
        d P q v (c _ (h P) q i l x) (c _ (h P) v j k y) =
          c _ (h P) _ _ o (Products.cup e r m P i j x y)
end IndexGeometry.TOP05.RationalCharacterSpec
