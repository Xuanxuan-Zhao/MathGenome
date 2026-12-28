import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Valuation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IntermediateField.Basic

namespace JointFoundations.FND03.Valued

/-- The universal property of a henselization, tested in a universe containing E and H.
For any larger target, all possible extensions factor through the relative
algebraic closure of the base there. This field embeds into an algebraic
closure of E and is Henselian since each required simple-root lift is algebraic. -/
def IsHenselization.{u,v,w} {E : Type u} [Field E] {H : Type v} [Field H]
    [Algebra E H] (A : ValuationSubring E) (B : ValuationSubring H) : Prop :=
  Algebra.IsAlgebraic E H ∧ Extends A B (algebraMap E H) ∧ Henselian B ∧
    ∀ (L : Type (max u v w)) [Field L] (C : ValuationSubring L), Henselian C →
      ∀ f : E →+* L, IsValuedEmbedding A C f →
        ∃! g : H →+* L, IsValuedEmbedding B C g ∧ g.comp (algebraMap E H) = f

/-- H represents Eʰ inside Ω with the valuation induced by V. -/
def IsHenselizationIn.{u,v,w} {E : Type u} [Field E] {Ω : Type v} [Field Ω]
    [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring E) (V : ValuationSubring Ω)
    (H : IntermediateField E Ω) : Prop :=
  Extends A V (algebraMap E Ω) ∧
    IsHenselization.{u,v,w} A (V.comap (algebraMap H Ω))

namespace Types

def IsHenselizationType.{u,v} :=
  ∀ {E : Type u} [Field E] {H : Type v} [Field H] [Algebra E H],
    ValuationSubring E → ValuationSubring H → Prop

def IsHenselizationInType.{u,v} :=
  ∀ {E : Type u} [Field E] {Ω : Type v} [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω],
    ValuationSubring E → ValuationSubring Ω → IntermediateField E Ω → Prop

end Types
end JointFoundations.FND03.Valued
