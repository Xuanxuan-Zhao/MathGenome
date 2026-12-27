import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.D05_01

namespace JointAnalysis.Loeb

variable {U : Ultrafilter ℕ}

def IsFiniteReal (x : StarReal U) : Prop :=
  ∃ R : ℝ, |x| ≤ standard U R

def IsStandardPart (x : StarReal U) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → |x - standard U a| < standard U ε

/-- Only the values at finite arguments are specified. -/
noncomputable def st (x : StarReal U) : ℝ :=
  Classical.epsilon (IsStandardPart x)

namespace Expected

def stUnique : Prop := ∀ {V : Ultrafilter ℕ} {x : StarReal V}, IsFiniteReal x →
  IsStandardPart x (st x) ∧ ∀ a : ℝ, IsStandardPart x a → a = st x

def stMono : Prop := ∀ {V : Ultrafilter ℕ} {x y : StarReal V},
  IsFiniteReal x → IsFiniteReal y → x ≤ y → st x ≤ st y

def stAdd : Prop := ∀ {V : Ultrafilter ℕ} {x y : StarReal V},
  IsFiniteReal x → IsFiniteReal y → IsFiniteReal (x + y) ∧ st (x + y) = st x + st y

def stMul : Prop := ∀ {V : Ultrafilter ℕ} {x y : StarReal V},
  IsFiniteReal x → IsFiniteReal y → IsFiniteReal (x * y) ∧ st (x * y) = st x * st y

def stAbs : Prop := ∀ {V : Ultrafilter ℕ} {x : StarReal V},
  IsFiniteReal x → IsFiniteReal |x| ∧ st |x| = |st x|

def infiniteSucc : Prop := ∀ {V : Ultrafilter ℕ}, IsFree V →
  ∀ n : ℕ, standard V n < starMk V (fun i => i + 1)

end Expected
end JointAnalysis.Loeb
