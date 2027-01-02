import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarEvaluation

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
open JointGeometry.Spectra.Specs SmashSpec Cobar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def Expected.differential : Prop :=
  ∀ {p n : ℕ} (c : Cups p (space p n)) (A : Action p n) (x : Group p n n)
    (X : ℕ → BasedSpace.{0}) (b : ∀ i, Cups p (pt (X i)))
    (π : ∀ i, Fin i → BasedMap (X i) (K (ZMod p) n))
    (d : ∀ i, Fin (i+2) → BasedMap (X (i+1)) (X i)),
    Nat.Prime p → IsCup c → (∀ i, IsCup (b i)) →
    (∀ i (r : Fin (i+2)) (t : Fin i) (w : Word),
      pullH (d i r) (ZMod p) _ (pullH (π i t) (ZMod p) _ (act A x w)) =
        (if t.val < r.val then pullH (π (i+1) t.castSucc) (ZMod p) _ (act A x w) else 0) +
        (if r.val ≤ t.val+1 then pullH (π (i+1) t.succ) (ZMod p) _ (act A x w) else 0)) →
    ∀ j : ℕ, 0 < j → ∀ i (v : V p n i j),
      eval c A x (b (i+1)) (π (i+1)) (δ p n i j v) =
        ∑ r : Fin (i+2), (-1 : ℤ)^r.val • pullH (d i r) (ZMod p) j (eval c A x (b i) (π i) v)

end IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
