import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddBarComparison

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
open JointGeometry.Spectra.Specs SmashSpec Cobar
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {p n i j : ℕ} {X Y : BasedSpace.{0}}
variable (c : Cups p (space p n)) (A : Action p n) (x : Group p n n)
  (b : Cups p (pt X))

/-- Read the projections from left to right, with the first class on the left
of the cup product of all subsequent classes. -/
def slots : (l : List (Slot p n)) → (Fin l.length → BasedMap X (K (ZMod p) n)) →
    H X (ZMod p) (l.map Sigma.fst).sum
  | [], _ => 0
  | [s], π => regrade (by simp) (pullH (π 0) (ZMod p) s.1 (monomialValue c A x s.2))
  | s :: t :: l, π => b _ _ (pullH (π 0) (ZMod p) s.1 (monomialValue c A x s.2))
      (slots (t :: l) (fun r => π r.succ))

variable (π : Fin i → BasedMap X (K (ZMod p) n))

def value (u : Basis p n i j) : H X (ZMod p) j :=
  regrade u.property.2 (slots c A x b u.val (fun r => π (Fin.cast u.property.1 r)))

def eval (v : V p n i j) : H X (ZMod p) j :=
  v.sum fun u a => a.val • value c A x b π u

namespace Expected
def annihilate : Prop :=
  ∀ {p j : ℕ} {X : BasedSpace.{0}} (y : H X (ZMod p) j), p • y = 0

def eval_zero : Prop :=
  ∀ {p n i j : ℕ} {X : BasedSpace.{0}} (c : Cups p (space p n)) (A : Action p n)
    (x : Group p n n) (b : Cups p (pt X)) (π : Fin i → BasedMap X (K (ZMod p) n)),
    eval c A x b π (0 : V p n i j) = 0

def eval_add : Prop :=
  ∀ {p n i j : ℕ} {X : BasedSpace.{0}} (c : Cups p (space p n)) (A : Action p n)
    (x : Group p n n) (b : Cups p (pt X)) (π : Fin i → BasedMap X (K (ZMod p) n)),
    Nat.Prime p → ∀ v w : V p n i j,
    eval c A x b π (v+w) = eval c A x b π v + eval c A x b π w

def eval_single : Prop :=
  ∀ {p n i j : ℕ} {X : BasedSpace.{0}} (c : Cups p (space p n)) (A : Action p n)
    (x : Group p n n) (b : Cups p (pt X)) (π : Fin i → BasedMap X (K (ZMod p) n)),
    Nat.Prime p → ∀ u : Basis p n i j,
    eval c A x b π (Finsupp.single u 1) = value c A x b π u

def eval_natural : Prop :=
  ∀ {p n i j : ℕ} {X Y : BasedSpace.{0}} (c : Cups p (space p n)) (A : Action p n)
    (x : Group p n n) (b : Cups p (pt X)) (π : Fin i → BasedMap X (K (ZMod p) n))
    (b' : Cups p (pt Y)), IsCup b → IsCup b' → ∀ (f : BasedMap Y X) (v : V p n i j),
    pullH f (ZMod p) j (eval c A x b π v) =
      eval c A x b' (fun r => (π r).comp f) v

end Expected
end IndexGeometry.TOP05.UniversalOddUpperBound.RowProduct
