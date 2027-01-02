import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideExchangeBlocks

namespace IndexGeometry.TOP08.SideMorse.Exchange
open Set
universe u

def exchangeProductsType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} {S : Schedule P Q},
    Disjoint (range P.free) (range Q.foot) → Prepared P Q S →
    ∀ (M : MarkedBlocks P Q S) {K : Height C}, K.h = S.read →
    ∃ (R : Piece K a (cut a b c) i j) (T : Piece K (cut a b c) c k q),
      (∀ p, P.graph (R.foot p) (Q.foot p)) ∧
      (∀ p, R.graph (P.foot p) (T.foot p)) ∧
      (∀ p, Q.graph (P.free p) (T.free p)) ∧
      (∀ p, T.graph (R.free p) (Q.free p)) ∧
      R.size = Q.size ∧ T.size = P.size ∧
      HEq R.inner M.advanced.inner ∧ HEq T.inner M.postponed.inner ∧
      R.foot = M.advanced.foot ∧ R.free = M.advanced.free ∧
      T.foot = M.postponed.foot ∧ T.free = M.postponed.free

end IndexGeometry.TOP08.SideMorse.Exchange
