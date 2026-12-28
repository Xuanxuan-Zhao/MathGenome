import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Gauss
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fundamental
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Coarsening
import Mathlib.GroupTheory.Finiteness

namespace JointFoundations.FND03.Valued.Laws
universe u v w

def finiteSides : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)),
    ValuedFunctionField h → NoTranscendenceDefect h →
    AddGroup.FG (Gamma B ⧸ (valueHom h).range) ∧
    (letI := (residueMap h).toAlgebra
     (⊤ : IntermediateField (Residue A) (Residue B)).FG)

def stagesEquality : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A W : ValuationSubring K} {U : ValuationSubring (Residue W)}
    {B : ValuationSubring L} (h : IsValuedEmbedding A B (algebraMap K L))
    (s : Stages W U (algebraMap K L)),
    Composite A W U → Composite B s.coarse s.induced →
    ValuedFunctionField h → NoTranscendenceDefect h →
    NoTranscendenceDefect s.first ∧
    (letI := (residueMap s.first).toAlgebra
     ValuedFunctionField s.second ∧ NoTranscendenceDefect s.second)

def towerEquality : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] {M : Type w} [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {A : ValuationSubring K} {B : ValuationSubring L} {C : ValuationSubring M}
    (h : IsValuedEmbedding A B (algebraMap K L))
    (k : IsValuedEmbedding B C (algebraMap L M))
    (l : IsValuedEmbedding A C (algebraMap K M)),
    ValuedFunctionField l → NoTranscendenceDefect l →
    NoTranscendenceDefect h ∧ NoTranscendenceDefect k

def rankBound : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)) (n : ℕ),
    rationalRank h ≤ n → valuationRank B ≤ valuationRank A + n

def algebraicRank : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    [Algebra.IsAlgebraic K L] {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) → valuationRank B = valuationRank A

end JointFoundations.FND03.Valued.Laws
