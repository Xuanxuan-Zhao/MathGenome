import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Character
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CharacterStages

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.CharacterProductsSpec
open Products ProductSpec PeriodicSpec PeriodicTheory BundleKSpec CharacterSpec ChernSpec
set_option maxHeartbeats 1800000

def result : Prop :=
  ∀ (t : Binary.{0}) b c p s (h : PairNice) (e : Compare.{0}) (r : ProductSpec.Pull.{0})
    (m : Product.{0}) (d : Internal) (w : Exterior),
    Extension t b c p s → PairMaps p h e r → CharacterStagesSpec.Stage t e r m →
    (∀ P : Pair.{0}, FiniteBased (space P) → FiniteBased (space (prod P P))) →
      (∀ P Q' q v i j (l : Valid q i) (k : Valid v j) (o : Valid (q+v) (i+j)) x y,
        w P Q' q v (c _ (h P) q i l x) (c _ (h Q') v j k y) =
          c _ (h (prod P Q')) _ _ o (Products.ext e r m P Q' i j x y)) →
      (∀ P q v i j (l : Valid q i) (k : Valid v j) (o : Valid (q+v) (i+j)) x y,
        d P q v (c _ (h P) q i l x) (c _ (h P) v j k y) =
          c _ (h P) _ _ o (Products.cup e r m P i j x y)) →
    ∀ (μ : ZRing) (ν : QRing) a u ch, AbsoluteLaws μ ν t a → Stable ν a u c p s ch →
      (∀ (Y : Type) [TopologicalSpace Y], Function.Injective (fun x : Q Y => box ν u x)) →
      Multiplicative ν ch h d w
end IndexGeometry.TOP05.CharacterProductsSpec
