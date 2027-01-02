import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PairStages

namespace PC2D1.FND05.PairPath
open PairStages Enumeration

def Visits (a : Node) (s : ℕ) : Prop :=
  a.length ≤ s ∧ a = (path s).1.take a.length

def Often (P : ℕ → Prop) : Prop := ∀ t, ∃ s ≥ t, P s

def TurnsLeft (a : Node) (s : ℕ) : Prop :=
  a.length ≤ s ∧ (path s).1.take (a.length+1) = a ++ [false]

def TruePath (f : ℕ → Node) : Prop :=
  f 0 = [] ∧ ∀ n, (f n).length = n ∧ Often (Visits (f n)) ∧
    ((Often (TurnsLeft (f n)) ∧ f (n+1) = f n ++ [false]) ∨
     (¬ Often (TurnsLeft (f n)) ∧ n % 2 = 0 ∧ f (n+1) = f n ++ [true]))

def LeftOf (a b : Node) : Prop :=
  ∃ p t u, b = p ++ true :: t ∧ a = p ++ false :: u

namespace Expected
def existence : Prop := ∃ f, TruePath f

def control : Prop := ∀ f, TruePath f → ∀ n, ∃ T R : ℕ,
  (∀ s ≥ T, ¬ LeftOf (path s).1 (f n)) ∧
  (∀ s a, protect a (f n) = true →
    (readBook (state s).1 a).1 ≤ R ∧ (readBook (state s).1 a).2 ≤ R) ∧
  (∀ s, bound (path s).2 (f n) ≤ R)

def quiet : Prop := ∀ n : ℕ, ∃ T : ℕ, ∀ s ≥ T, ∀ m < n, ∀ x, action s ≠ some (m,x)

def diagonal : Prop := ∀ k i, ¬ ∀ x,
  (x ∈ finalSet i → 1 ∈ Register.phi k x) ∧ (x ∉ finalSet i → 0 ∈ Register.phi k x)

def noncomputableSets : Prop := ∀ i, ¬ DecidableSet (finalSet i)
end Expected
end PC2D1.FND05.PairPath
