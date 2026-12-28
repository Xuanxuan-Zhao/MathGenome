import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Conjugacy

namespace JointFoundations.FND03.Valued.Laws
open Polynomial
universe u v w

def simple_lift_unique : Prop :=
  ∀ {K : Type u} [Field K] {A : ValuationSubring K} (p : A[X]) {x y : A},
    p.eval x = 0 → p.eval y = 0 →
    IsLocalRing.residue A x = IsLocalRing.residue A y →
    (derivative (p.map (IsLocalRing.residue A))).eval (IsLocalRing.residue A x) ≠ 0 →
    x = y

def henselian_iff_unique : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [IsAlgClosure K L] (A : ValuationSubring K),
    Henselian A ↔ ∃! B : ValuationSubring L, IsValuedEmbedding A B (algebraMap K L)

def henselian_algebraic : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {A : ValuationSubring K} {B : ValuationSubring L},
    Henselian A → IsValuedEmbedding A B (algebraMap K L) → Henselian B

def conjugate_values : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [IsAlgClosure K L] {E : Type w} [Field E] [Algebra K E]
    {A : ValuationSubring K} {B : ValuationSubring L},
    Henselian A → IsValuedEmbedding A B (algebraMap K L) →
    ∀ (f g : E →ₐ[K] L) (x : E), value B (f x) = value B (g x)

end JointFoundations.FND03.Valued.Laws
