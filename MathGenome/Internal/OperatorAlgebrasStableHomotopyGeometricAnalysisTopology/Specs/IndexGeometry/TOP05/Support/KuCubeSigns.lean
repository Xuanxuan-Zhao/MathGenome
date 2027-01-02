import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.BottDiagonalProduct

open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.KuCubeSignsSpec
universe u
open BottDiagonalMapSpec BottDiagonalProductSpec ConnectiveSpec

def orientation : Prop :=
  ∀ (X : BasedSpace.{u}) (p : ℕ) [NeZero p] (s : Equiv.Perm (Fin p))
    (x y : CubicalLoop p X), (∀ t, y t = x (t ∘ s)) →
    (⟦y⟧ : HomotopyGroup.Pi p X X.point) =
      if s.sign = 1 then (⟦x⟧ : HomotopyGroup.Pi p X X.point) else @Inv.inv (HomotopyGroup (Fin p) X X.point) _ ⟦x⟧

def stable : Prop :=
  ∀ (M : Model) (d k n : ℕ) (h : (d : ℤ) + k = n + (2 : ℤ))
    (s : Equiv.Perm (Fin (n+2))) (x y : CubeAt (spectrum M.a M.v) k n),
    (∀ t, y t = x (t ∘ s)) →
    cls (spectrum M.a M.v) d h y = (s.sign : ℤ) • cls (spectrum M.a M.v) d h x ∧
    M.c d (cls (spectrum M.a M.v) d h y) =
      (s.sign : ℤ) * M.c d (cls (spectrum M.a M.v) d h x)

end IndexGeometry.TOP05.KuCubeSignsSpec
