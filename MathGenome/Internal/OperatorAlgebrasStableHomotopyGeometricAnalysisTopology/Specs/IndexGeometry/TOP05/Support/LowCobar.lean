import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.MilnorConvolution
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
namespace IndexGeometry.TOP05.LowCobarSpec

/-- Polynomial basis of MilnorSpec.Index at two, omitting the empty τ list.
The empty ξ list denotes 1 and is excluded in normalized words. -/
abbrev Letter := List ℕ
abbrev Bar := List Letter
abbrev K := ZMod 2
abbrev Chains := Bar →₀ K

def deg (l : Letter) := (l.map (MilnorSpec.xiDeg 2)).sum
def valid (l : Letter) : Prop :=
  l ≠ [] ∧ (∀ i ∈ l, 0 < i) ∧ l.Pairwise (· ≤ ·)
def grade (s : ℕ) (t : ℤ) (w : Bar) : Prop :=
  (∀ a ∈ w, valid a) ∧ w.length = s ∧ ((w.map deg).sum : ℕ) = t
def piece (s : ℕ) (t : ℤ) (x : Chains) : Prop :=
  ∀ w ∈ x.support, grade s t w

def bar (w : Bar) : Chains := Finsupp.single w 1

/-- Expand the multiplicative Milnor diagonal with multiplicities.
Generator zero denotes the unit on either side. -/
def gen (i : ℕ) : Letter := if i = 0 then [] else [i]
def diagonal : Letter → List (Letter × Letter)
  | [] => [([],[])]
  | k :: l => (List.range (k+1)).flatMap fun i =>
      (diagonal l).map fun z =>
        (((List.replicate (2^i) (gen (k-i))).flatten ++ z.1).mergeSort,
          (gen i ++ z.2).mergeSort)

def reduced (a : Letter) :=
  (diagonal a).filter fun z => !z.1.isEmpty && !z.2.isEmpty

def prepend (a : Letter) : Chains →ₗ[K] Chains :=
  Finsupp.linearCombination K fun w => bar (a :: w)

def split (a : Letter) (w : Bar) : Chains :=
  ((reduced a).map fun z => bar (z.1 :: z.2 :: w)).sum

/-- Trivial sphere coefficient in degree zero. -/
def onBar : Bar → Chains
  | [] => 0
  | a :: w => split a w + prepend a (onBar w)
def d : Chains →ₗ[K] Chains := Finsupp.linearCombination K onBar

def boundary (s : ℕ) (t : ℤ) (x : Chains) : Prop :=
  ∃ y, piece (s-1) t y ∧ d y = x

def h0 (s : ℕ) : Bar := List.replicate s [1]
def h1 : Bar := [[1,1]]

/-- Cartan coordinates on admissible operations, in the same convention
as the Milnor basis proof. -/
def pair (a : Letter) (w : UniversalHomologySpec.Word) :=
  MilnorConvolutionSpec.test 2 (a,[]) w

def letters : Prop :=
  (∀ w : UniversalHomologySpec.StableWord 2 1, w.val = [1] ∧ pair [1] w.val = 1) ∧
  (∀ w : UniversalHomologySpec.StableWord 2 2, w.val = [2] ∧ pair [1,1] w.val = 1) ∧
  pair [2] [3] = 0 ∧ pair [2] [2,1] = 1 ∧ pair [1,1,1] [3] = 1 ∧
  d (bar [[1]]) = 0 ∧ d (bar h1) = 0 ∧
  d (bar [[2]]) = bar (h1 ++ h0 1) ∧
  d (bar [[1,1,1]]) = bar (h1 ++ h0 1) + bar (h0 1 ++ h1) ∧
  boundary 2 3 (bar (h0 1 ++ h1)) ∧ boundary 2 3 (bar (h1 ++ h0 1))

/-- In these gradings every cochain is a cycle and every incoming
boundary vanishes, so the displayed generator is a basis in cohomology. -/
def line (s : ℕ) (t : ℤ) (w : Bar) : Prop :=
  piece s t (bar w) ∧ bar w ≠ 0 ∧
  (∀ x, piece s t x → d x = 0 ∧ (x = 0 ∨ x = bar w)) ∧
  ∀ x, boundary s t x → x = 0

def groups : Prop :=
  (∀ (s : ℕ) (t : ℤ), t < s → ∀ x, piece s t x → x = 0) ∧
  (∀ s : ℕ, line s s (h0 s)) ∧ line 1 2 h1 ∧
  ∀ s : ℕ, s ≠ 1 → ∀ x, piece s (s+1 : ℤ) x →
    d x = 0 ∧ boundary s (s+1 : ℤ) x

end IndexGeometry.TOP05.LowCobarSpec
