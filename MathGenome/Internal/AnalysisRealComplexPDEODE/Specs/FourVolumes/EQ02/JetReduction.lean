import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

open Set
noncomputable section
namespace FourVolumes.EQ02.Jet
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def D (I : Set ℝ) (y : ℝ → E) : ℕ → ℝ → E
  | 0 => y
  | k+1 => derivWithin (D I y k) I

/-- The order of the equation is n+1. -/
def jet (n : ℕ) (I : Set ℝ) (y : ℝ → E) (t : ℝ) (i : Fin (n+1)) : E :=
  D I y i.val t

variable {n : ℕ}
def first (Y : ℝ → Fin (n+1) → E) (t : ℝ) : E := Y t 0

def field (G : ℝ → (Fin (n+1) → E) → E) (t : ℝ) (z : Fin (n+1) → E)
    (i : Fin (n+1)) : E :=
  if h : i.val + 1 < n+1 then z ⟨i.val + 1, h⟩ else G t z

def Higher (U : Set (ℝ × (Fin (n+1) → E))) (G : ℝ → (Fin (n+1) → E) → E)
    (I : Set ℝ) (y : ℝ → E) : Prop :=
  SolutionInterval I ∧ GraphIn U I (jet n I y) ∧
  (∀ k ≤ n, DifferentiableOn ℝ (D I y k) I) ∧
  ∀ t ∈ I, D I y (n+1) t = G t (jet n I y t)

def Reduction : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} {U : Set (ℝ × (Fin (n+1) → E))} {G : ℝ → (Fin (n+1) → E) → E},
    IsOpen U → ContinuousOn (Function.uncurry G) U →
    ContinuousOn (Function.uncurry (field G)) U ∧
    (∀ I y, Higher U G I y ↔ ClassicalSolution U (field G) I (jet n I y)) ∧
    (∀ I (y : ℝ → E), first (jet n I y) = y) ∧
    (∀ I Y, ClassicalSolution U (field G) I Y →
      Higher U G I (first Y) ∧ EqOn (jet n I (first Y)) Y I) ∧
    (∀ I Y s ξ, ClassicalIVP U (field G) I Y s ξ ↔
      Higher U G I (first Y) ∧ EqOn (jet n I (first Y)) Y I ∧
      BasedAt I (jet n I (first Y)) s ξ) ∧
    (∀ I J, SolutionInterval I → I ⊆ J →
      (∀ y, Higher U G J y → Higher U G I y ∧ EqOn (jet n I y) (jet n J y) I) ∧
      (∀ Y, ClassicalSolution U (field G) J Y → ClassicalSolution U (field G) I Y)) ∧
    (∀ I y J z, Higher U G I y → Higher U G J z →
      (ExtendsCurve I y J z ↔ ExtendsCurve I (jet n I y) J (jet n J z))) ∧
    (∀ I Y J Z, ClassicalSolution U (field G) I Y → ClassicalSolution U (field G) J Z →
      (ExtendsCurve I Y J Z ↔ ExtendsCurve I (first Y) J (first Z)))

end FourVolumes.EQ02.Jet
