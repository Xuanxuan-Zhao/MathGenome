import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPowerEvaluation
noncomputable section
open CategoryTheory HomologicalComplex P202Specs.SingularChains
open P202Specs.RelativeSingularChains (Pair projection)
universe w
namespace IndexGeometry.TOP05.OddCartanProductSpec
open ProductSpec OddPowerSpec OddEvaluationSpec OddDiagonalSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {p n m : ℕ} {X : TopCat.{w}}
abbrev mult (p : ℕ) := LinearMap.mul ℤ (ZMod p)
def move (h : m=n) (a : Co X m (ZMod p)) : Co X n (ZMod p) := h ▸ a
def ExactOn (S : Set (Set X)) (a : Co X n (ZMod p)) : Prop :=
  (n = 0 → a = 0) ∧ ∀ k (e : n = k+1), ∃ b : Co X k (ZMod p),
    (∀ U ∈ S, pull (Pair.mk X U).inclusion b = 0) ∧ ProductSpec.d b = move e a
def unscaled (D : Diagonal.{w} p) (i : ℕ) (a : Co X n (ZMod p)) :
    Co X (deg p i n) (ZMod p) :=
  if 2*i ≤ n then (evaluate a).comp (realize (D.D ((n-2*i)*(p-1))) X (deg p i n)) else 0

def raw (D : Diagonal.{w} p) (a : Co X m (ZMod p)) (r : ℕ) :
    Co X (p*m-r) (ZMod p) :=
  (evaluate a).comp (realize (D.D r) X (p*m-r))

def evenTerm (D : Diagonal.{w} p) (a : Co X m (ZMod p)) (b : Co X n (ZMod p))
    (l : ℕ) (r : ℕ × ℕ) : Co X l (ZMod p) :=
  if h : Even r.1 ∧ Even r.2 ∧ p*m-r.1 + (p*n-r.2) = l then
    move h.2.2 (cup (mult p) rfl (raw D a r.1) (raw D b r.2))
  else 0

def fullTerms (D : Diagonal.{w} p) (i : ℕ) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)) :=
  ∑ r ∈ Finset.HasAntidiagonal.antidiagonal ((m+n-2*i)*(p-1)),
    evenTerm D a b (deg p i (m+n)) r

def FullLaw (D : Diagonal.{w} p) : Prop :=
  ∀ (X : TopCat.{w}) (U V : Set X) (i m n : ℕ) (a : Co X m (ZMod p)) (b : Co X n (ZMod p)),
    2*i ≤ m+n → d a = 0 → d b = 0 → pull (Pair.mk X U).inclusion a = 0 →
    pull (Pair.mk X V).inclusion b = 0 →
    ExactOn {U,V} (unscaled D i (cup (mult p) rfl a b) -
      (-1 : ZMod p)^(p.choose 2*m*n) • fullTerms D i a b)

def fullProduct : Prop := ∀ p : ℕ, p.Prime → Odd p → ∀ D : Diagonal.{w} p, FullLaw D
end IndexGeometry.TOP05.OddCartanProductSpec
