import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CompactMap
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.CoordinateDegree

noncomputable section
open Set
namespace Specs.FourVolumeAnalysis.AN17
universe u

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Values of S off the closure are immaterial. A finite lower bound δ
also works when the boundary infimum is infinite. -/
def LSApprox (U : Set X) (T : ↥(closure U) → X) (E : Submodule ℝ X) (S : X → E) : Prop :=
  ContinuousOn S (closure U) ∧ ∃ r δ : ℝ, 0 ≤ r ∧ 4 * r < δ ∧
    (∀ x : ↥(closure U), ‖(S x : X) - T x‖ ≤ r) ∧
    ∀ x : ↥(closure U), x.val ∈ frontier U → δ ≤ ‖x.val - T x‖

def LSInteger (U : Set X) (T : ↥(closure U) → X) (k : ℤ) : Prop :=
  ∃ (E : Submodule ℝ X) (_ : FiniteDimensional ℝ E) (S : X → E),
    LSApprox U T E S ∧ Brouwer.finiteDegreeValue (fun x : E => x - S x)
      (Subtype.val ⁻¹' U) 0 = k

def lsDegreeType :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (U : Set X),
    (↥(closure U) → X) → ℤ

def lsDegreeValue : lsDegreeType.{u} := fun {_} [_] [_] U T =>
  Classical.epsilon (LSInteger U T)

def lsApprox_exists : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} {T : ↥(closure U) → X}, CompactMap T →
    (∀ x : ↥(closure U), x.val ∈ frontier U → x.val ≠ T x) →
    ∃ (E : Submodule ℝ X) (_ : FiniteDimensional ℝ E) (S : X → E), LSApprox U T E S

/-- Every allowable choice computes the same integer. -/
def lsDegree_eq : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {U : Set X} {T : ↥(closure U) → X} (E : Submodule ℝ X) [FiniteDimensional ℝ E]
    (S : X → E), IsOpen U → Bornology.IsBounded U → LSApprox U T E S →
    lsDegreeValue U T = Brouwer.finiteDegreeValue (fun x : E => x - S x)
      (Subtype.val ⁻¹' U) 0

def lsDegree_empty : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ↥(closure (∅ : Set X)) → X), lsDegreeValue ∅ T = 0

def lsDegree_subsingleton : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [Subsingleton X]
    {U : Set X} (T : ↥(closure U) → X), U.Nonempty → lsDegreeValue U T = 1

end Specs.FourVolumeAnalysis.AN17
