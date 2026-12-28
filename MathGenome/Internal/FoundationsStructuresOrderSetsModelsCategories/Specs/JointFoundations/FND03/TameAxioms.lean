import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TamePerfect
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuedInterpret
import Mathlib.RingTheory.Norm.Transitivity

open FirstOrder FirstOrder.Language
namespace JointFoundations.FND03.Valued.Laws
open ValuedSyntax
universe u v

def value_norm : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [FiniteDimensional K L] {A : ValuationSubring K} {B : ValuationSubring L},
    Henselian A → IsValuedEmbedding A B (algebraMap K L) →
    ∀ x : L, x ≠ 0 → value B (algebraMap K L (Algebra.norm K x)) =
      Module.finrank K L • value B x

def tame_dimension : Prop :=
  ∀ d : ℕ, ∃ σ : divLanguage.Sentence,
    ∀ {K : Type u} [Field K] (A : ValuationSubring K), Henselian A →
      PerfectField (Residue A) →
      letI := divStructure A
      (K ⊨ σ ↔ ∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L]
        (B : ValuationSubring L) (h : IsValuedEmbedding A B (algebraMap K L)),
        Module.finrank K L = d → FiniteTameConditions h)

def tame_axioms : Prop :=
  ∃ T : divLanguage.Theory, ∀ {K : Type u} [Field K] (A : ValuationSubring K),
    letI := divStructure A
    K ⊨ T ↔ Tame A

end JointFoundations.FND03.Valued.Laws
