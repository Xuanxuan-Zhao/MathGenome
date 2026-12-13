import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Cube
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Av

open AlgebraicGeometry CategoryTheory MonoidalCategory GeoVolumeTwo
open MonObj GrpObj
universe u

namespace Specs.GeoVolumeTwo.MOD02

def cube : Prop := Specs.GeoVolumeTwo.Cube.theoremOfCube.{u}

def square : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A], IsAbelianVariety A →
    ∀ (L : LineBundle A.left) (a b : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ A),
    Nonempty (GeoVolumeTwo.tensor
      ((modulePullback (translation A (a * b)).left).obj L.val) L.val ≅
      GeoVolumeTwo.tensor ((modulePullback (translation A a).left).obj L.val)
        ((modulePullback (translation A b).left).obj L.val))

def symmetricPower : Prop :=
  ∀ {k : Type u} [Field k] (A : SchemeOverRing k) [GrpObj A], IsAbelianVariety A →
    ∀ (L : LineBundle A.left),
    Nonempty ((modulePullback (intMultiplication A (-1)).left).obj L.val ≅ L.val) →
    ∀ n : ℕ, 1 ≤ n →
    Nonempty ((modulePullback (intMultiplication A n).left).obj L.val ≅
      GeoVolumeTwo.intPower L.val ((n : ℤ) ^ 2))

end Specs.GeoVolumeTwo.MOD02
