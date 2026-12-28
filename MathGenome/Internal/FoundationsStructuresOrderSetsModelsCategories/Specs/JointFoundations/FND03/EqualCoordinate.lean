import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoordinateDensity
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CyclicForms
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

namespace JointFoundations.FND03.Valued.Laws
open Module IntermediateField
universe u v w

def coordinatePField : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) [Fact p.Prime] [CharP F p] (t : F),
    ValueCoordinate i p t ∨ ResidueCoordinate i p t →
    t ∉ (frobenius F p).fieldRange ∧
    (frobenius F p).fieldRange⟮t⟯ = ⊤ ∧ finrank (frobenius F p).fieldRange F = p

def coordinatePResidue : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) [Fact p.Prime] [CharP F p] (t : F),
    ResidueCoordinate i p t → ∀ [CharP (Residue B) p],
    finrank (frobenius (Residue B) p).fieldRange (Residue B) = p

def equalCyclic : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) [Fact p.Prime] [CharP F p] (t : F),
    ValueCoordinate i p t ∨ ResidueCoordinate i p t →
    ∀ {L : Type w} [Field L] [Algebra F L] [FiniteDimensional F L]
      [IsGalois F L] [IsCyclic Gal(L/F)] {C : ValuationSubring L}
      (j : IsValuedEmbedding B C (algebraMap F L)), finrank F L = p → DegreeEquality j

def equalPure : Prop :=
  ∀ {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {A : ValuationSubring K} {B : ValuationSubring F}
    (i : IsValuedEmbedding A B (algebraMap K F)) (p : ℕ) [Fact p.Prime] [CharP F p] (t : F),
    ValueCoordinate i p t ∨ ResidueCoordinate i p t →
    ∀ {L : Type w} [Field L] [Algebra F L] [FiniteDimensional F L]
      [IsPurelyInseparable F L] {C : ValuationSubring L}
      (j : IsValuedEmbedding B C (algebraMap F L)), finrank F L = p →
      Set.range (fun x : L => x ^ p) = Set.range (algebraMap F L) ∧
      DegreeEquality j ∧ (ValueCoordinate i p t → ramificationIndex j = p) ∧
      (ResidueCoordinate i p t → residueDegree j = p)

end JointFoundations.FND03.Valued.Laws
