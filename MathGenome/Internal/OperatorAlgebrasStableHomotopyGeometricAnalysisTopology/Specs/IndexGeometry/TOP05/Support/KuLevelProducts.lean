import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.KuLevelSigns

noncomputable section
open JointGeometry.Spectra.Specs
open scoped unitInterval
namespace IndexGeometry.TOP05.KuLevelProductsSpec
open BottDiagonalMapSpec ConnectiveSpec ConfigurationSpec OrthogonalSpec

def coeff (M : Model) (l : ℕ) : ∀ p : ℕ, CubicalLoop p (level l) → l ≤ p → ℤ
  | 0, _, _ => 0
  | 1, x, h => KuLevelSignsSpec.C M (l+1) 0
      (mapLoop ((spectrum M.a M.v).obj.structureMap l) (suspendLoop x)) (by omega)
  | n+2, x, h => KuLevelSignsSpec.C M l n x h

def product : Prop := ∀ M : Model,
  coeff M 1 3 M.f (by decide) = M.ε ∧
  (∃ e : Rep 0, (∀ w, e w = M.a (circle 0 (w 0)) M.m.one) ∧
    coeff M 1 1 e le_rfl = 1) ∧
  ∀ l r p q : ℕ, ∀ (h : l ≤ p) (k : r ≤ q), 0 < p → 0 < q →
    ∀ (x : CubicalLoop p (level l)) (y : CubicalLoop q (level r))
      (z : CubicalLoop (p+q) (level (l+r))),
      (∀ (u : Fin p → I) (v : Fin q → I), z (Fin.append u v) = M.m.pair l r (x u) (y v)) →
      coeff M (l+r) (p+q) z (by omega) =
        (-1 : ℤ)^(l*r) * coeff M l p x h * coeff M r q y k

end IndexGeometry.TOP05.KuLevelProductsSpec
