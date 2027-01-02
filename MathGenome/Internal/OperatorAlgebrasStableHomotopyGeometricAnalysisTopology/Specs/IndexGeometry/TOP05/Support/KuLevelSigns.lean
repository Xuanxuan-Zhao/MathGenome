import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.KuCubeSigns

noncomputable section
open JointGeometry.Spectra.Specs
namespace IndexGeometry.TOP05.KuLevelSignsSpec
open BottDiagonalMapSpec BottDiagonalProductSpec ConnectiveSpec ConfigurationSpec PermutationSpec

def C (M : Model) (l n : ℕ) (x : CubicalLoop (n+2) (level l)) (h : l ≤ n+2) : ℤ :=
  M.c (n+2-l) (cls (spectrum M.a M.v) (n+2-l : ℕ) (k := l) (n := n) (by omega) x)

def CType := ∀ (_ : Model) (l n : ℕ), CubicalLoop (n+2) (level l) → l ≤ n+2 → ℤ

def domain : Prop :=
  ∀ (M : Model) (l n : ℕ) (h : l ≤ n+2) (s : Equiv.Perm (Fin (n+2)))
    (x y : CubicalLoop (n+2) (level l)), (∀ t, y t = x (t ∘ s)) →
    C M l n y h = (s.sign : ℤ) * C M l n x h

def target : Prop :=
  ∀ (M : Model) (l n : ℕ) (h : l ≤ n+2) (s : Equiv.Perm (Fin l))
    (x y : CubicalLoop (n+2) (level l)), (∀ t, y t = M.a (permutation s) (x t)) →
    C M l n y h = (s.sign : ℤ) * C M l n x h

def suspension : Prop :=
  ∀ (M : Model) (l n : ℕ) (h : l ≤ n+2) (x : CubicalLoop (n+2) (level l)),
    C M (l+1) (n+1) (mapLoop ((spectrum M.a M.v).obj.structureMap l) (suspendLoop x))
      (by omega) = C M l n x h

end IndexGeometry.TOP05.KuLevelSignsSpec
