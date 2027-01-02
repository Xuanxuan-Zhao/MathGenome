import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPower
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerDiagonal

noncomputable section
open CategoryTheory
open P202Specs.RelativeSingularChains (Pair)
universe w
namespace IndexGeometry.TOP05.OddEvaluationSpec
open OddPowerSpec OddDiagonalSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

def nu (p n : ℕ) : ZMod p :=
  (-1) ^ (n.choose 2 * ((p-1)/2)) * (Nat.factorial ((p-1)/2) : ZMod p)^n

/-- Normalization for signed left rotation, unsigned evaluation and coboundary
by precomposition. For an odd prime p, write m = (p−1)/2. When 2i ≤ n,
the raw connecting factor from degree n to n+1 is (−1)^((n+1)m) m!.
Multiplying it by `scalar p i (n+1)` gives `scalar p i n`. -/
def scalar (p i n : ℕ) : ZMod p :=
  (-1)^(i + n) * nu p n

def formula {p n : ℕ} (D : Diagonal.{w} p) {X : TopCat.{w}} (i : ℕ)
    (a : Co X n (ZMod p)) : Co X (deg p i n) (ZMod p) :=
  if 2*i ≤ n then scalar p i n •
    (evaluate a).comp (realize (D.D ((n-2*i)*(p-1))) X (deg p i n)) else 0

def Realizes {p : ℕ} (D : Diagonal.{w} p) (P : Powers.{w} p) : Prop :=
  ∀ (X : Pair.{w}) (i n : ℕ) (a : (RC X (ZMod p)).cycles (n : ℤ)),
    ∃ b : (RC X (ZMod p)).cycles (deg p i n : ℤ),
      rVal X _ _ b = formula D i (rVal X _ n a) ∧
      rClass X _ _ b = P X i n (rClass X _ n a)

def construction : Prop := ∀ p : ℕ, Nat.Prime p → Odd p → ∀ D : Diagonal.{w} p,
  ∃ P : Powers.{w} p, Realizes D P ∧
    (∀ {X Y : Pair.{w}} (f : X ⟶ Y) i n x,
      P X i n (hPull f (ZMod p) n x) = hPull f (ZMod p) _ (P Y i n x)) ∧
    (∀ X i n, n < 2*i → P X i n = 0) ∧
    ∀ (X : Pair.{w}) (c : Cups p X), IsCup c → ∀ i (x : Coh p X (2*i)),
      P X i (2*i) x =
        regrade (by unfold deg; rw [Nat.succ_mul,Nat.mul_comm (p-1)]; ring) (iterateCup c x (p-1))

def comparison : Prop := ∀ p : ℕ, Nat.Prime p → Odd p → ∀ A B : Diagonal.{w} p,
  ∀ (X : Pair.{w}) (n r m : ℕ) (a : (RC X (ZMod p)).cycles (n : ℤ)),
    ∃ h : Co X.space m (ZMod p), pull X.inclusion h = 0 ∧
      d h = (evaluate (rVal X _ n a)).comp (realize (A.D r) X.space (m+1)) -
        (evaluate (rVal X _ n a)).comp (realize (B.D r) X.space (m+1))

def scalars : Prop := ∀ p : ℕ, Nat.Prime p → Odd p →
  (∀ i, scalar p i (2*i) = 1) ∧
  ∀ i j n r, scalar p (i+j) (n+r) * (-1)^(p.choose 2*n*r) =
    scalar p i n * scalar p j r
end IndexGeometry.TOP05.OddEvaluationSpec
