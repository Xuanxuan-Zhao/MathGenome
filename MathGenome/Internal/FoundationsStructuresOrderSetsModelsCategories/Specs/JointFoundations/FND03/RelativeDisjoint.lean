import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TamePerfect
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.HenselUnique
import Mathlib.FieldTheory.PurelyInseparable.Basic

namespace JointFoundations.FND03.Valued.Laws
universe u v w z

def relative_perfect_henselian : Prop :=
  ∀ {E : Type u} [Field E] {M : Type v} [Field M] [Algebra E M]
    {A : ValuationSubring E} {V : ValuationSubring M},
    IsValuedEmbedding A V (algebraMap E M) → Tame V →
    (∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M)) →
    PerfectField E ∧ Henselian A

def relative_residue : Prop :=
  ∀ {E : Type u} [Field E] {M : Type v} [Field M] [Algebra E M]
    {A : ValuationSubring E} {V : ValuationSubring M}
    (i : IsValuedEmbedding A V (algebraMap E M)), Henselian V →
    (∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M)) →
    letI := (residueMap i).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue V) →
    IsPurelyInseparable (Residue A) (Residue V)

/-- L is the compositum BM, expressed by generation over M. -/
def relative_compositum : Prop :=
  ∀ {E : Type u} [Field E] {M : Type v} [Field M] [Algebra E M]
    {B : Type w} [Field B] [Algebra E B] [FiniteDimensional E B]
    {L : Type z} [Field L] [Algebra E L] [Algebra M L] [Algebra B L]
    [IsScalarTower E M L] [IsScalarTower E B L] [PerfectField E],
    (∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M)) →
    IntermediateField.adjoin M (Set.range (algebraMap B L)) = ⊤ →
    FiniteDimensional M L ∧ Module.finrank M L = Module.finrank E B ∧
    ∀ x : L, IsAlgebraic B x → x ∈ Set.range (algebraMap B L)

def relative_compositum_residue : Prop :=
  ∀ {E : Type u} [Field E] {M : Type v} [Field M] [Algebra E M]
    {B : Type w} [Field B] [Algebra E B] [FiniteDimensional E B]
    {L : Type z} [Field L] [Algebra E L] [Algebra M L] [Algebra B L]
    [IsScalarTower E M L] [IsScalarTower E B L]
    {A : ValuationSubring E} {V : ValuationSubring M}
    {W : ValuationSubring B} {U : ValuationSubring L}
    (i : IsValuedEmbedding A V (algebraMap E M)),
    IsValuedEmbedding A W (algebraMap E B) →
    IsValuedEmbedding V U (algebraMap M L) →
    ∀ j : IsValuedEmbedding W U (algebraMap B L), Tame V →
    (∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M)) →
    IntermediateField.adjoin M (Set.range (algebraMap B L)) = ⊤ →
    letI := (residueMap i).toAlgebra
    letI := (residueMap j).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue V) →
    Algebra.IsAlgebraic (Residue W) (Residue U) ∧
    IsPurelyInseparable (Residue W) (Residue U)

end JointFoundations.FND03.Valued.Laws
