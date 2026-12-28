import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Tame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.HenselData

noncomputable section
namespace JointFoundations.FND03.Valued
universe u v
variable {K : Type u} [Field K] {F : Type v} [Field F]
  {A : ValuationSubring K} {B : ValuationSubring F} [Algebra K F]
  (i : IsValuedEmbedding A B (algebraMap K F))

def CoordinateBase (p : ℕ) : Prop :=
  p.Prime ∧ CharP (Residue B) p ∧ IsAlgClosed K ∧ Henselian B ∧
  valuationRank B = 1 ∧ Algebra.trdeg K F = 1 ∧ NoTranscendenceDefect i

def ValueTranscendental (t : F) : Prop :=
  ∃ ht : t ≠ 0, ∀ n : ℕ, 0 < n →
    n • finiteValue B (Units.mk0 t ht) ∉ (valueHom i).range

def ResidueTranscendental (t : F) : Prop :=
  letI := (residueMap i).toAlgebra
  value B t = 0 ∧ Transcendental (Residue A) (residue B t)

def ValueCoordinate (p : ℕ) (t : F) : Prop :=
  CoordinateBase i p ∧ ValueTranscendental i t ∧
    let E := IntermediateField.adjoin K ({t} : Set F)
    IsHenselization.{v,v,v} (B.comap (algebraMap E F)) B

/-- H is the copy of the henselization inside F. Its residue image is
exactly the rational residue field. The lift has degree equal to the
separable residue degree and trivial value index. -/
def ResidueCoordinate (p : ℕ) (t : F) : Prop :=
  CoordinateBase i p ∧ ResidueTranscendental i t ∧
    let E := IntermediateField.adjoin K ({t} : Set F)
    ∃ H : IntermediateField E F,
      let V := B.comap (algebraMap H F)
      IsHenselization.{v,v,v} (B.comap (algebraMap E F)) V ∧
      (∃ a : F, IntermediateField.adjoin H ({a} : Set F) = ⊤) ∧
      FiniteDimensional H F ∧
      ∃ j : IsValuedEmbedding V B (algebraMap H F),
        ramificationIndex j = 1 ∧ DegreeEquality j ∧
        (letI := (residueMap j).toAlgebra
         Algebra.IsSeparable (Residue V) (Residue B)) ∧
        (letI := (residueMap i).toAlgebra
         Set.range (residueMap j) =
           (IntermediateField.adjoin (Residue A) ({residue B t} : Set (Residue B)) :
             Set (Residue B)))

/-- Mixed characteristic notation in the base group, with the total value map. -/
def coordinateLambda (V : ValuationSubring K) (p : ℕ) : WithTop (Gamma V) :=
  value V (p : K)

/-- The source's choice of C in the algebraically closed base. -/
def kummerConstant (K : Type u) [Field K] [IsAlgClosed K] (p : ℕ) (hp : p.Prime) : K :=
  (IsAlgClosed.exists_pow_nat_eq (-(p : K)) (Nat.sub_pos_of_lt hp.one_lt)).choose

/-- In mixed characteristic this is p λ / (p - 1), computed as v(C^p). -/
def coordinateTau [IsAlgClosed K] (V : ValuationSubring K) (p : ℕ) (hp : p.Prime) :
    WithTop (Gamma V) :=
  value V (kummerConstant K p hp ^ p)

namespace Types
def CoordinateBaseType := ∀ {K : Type u} [Field K] {F : Type v} [Field F] {A : ValuationSubring K} {B : ValuationSubring F} [Algebra K F], IsValuedEmbedding A B (algebraMap K F) → ℕ → Prop
def ValueTranscendentalType := ∀ {K : Type u} [Field K] {F : Type v} [Field F] {A : ValuationSubring K} {B : ValuationSubring F} [Algebra K F], IsValuedEmbedding A B (algebraMap K F) → F → Prop
def ResidueTranscendentalType := ∀ {K : Type u} [Field K] {F : Type v} [Field F] {A : ValuationSubring K} {B : ValuationSubring F} [Algebra K F], IsValuedEmbedding A B (algebraMap K F) → F → Prop
def ValueCoordinateType := ∀ {K : Type u} [Field K] {F : Type v} [Field F] {A : ValuationSubring K} {B : ValuationSubring F} [Algebra K F], IsValuedEmbedding A B (algebraMap K F) → ℕ → F → Prop
def ResidueCoordinateType := ∀ {K : Type u} [Field K] {F : Type v} [Field F] {A : ValuationSubring K} {B : ValuationSubring F} [Algebra K F], IsValuedEmbedding A B (algebraMap K F) → ℕ → F → Prop
def coordinateLambdaType := ∀ {K : Type u} [Field K] (V : ValuationSubring K), ℕ → WithTop (Gamma V)
def kummerConstantType := ∀ (K : Type u) [Field K] [IsAlgClosed K] (p : ℕ), p.Prime → K
def coordinateTauType := ∀ {K : Type u} [Field K] [IsAlgClosed K] (V : ValuationSubring K) (p : ℕ), p.Prime → WithTop (Gamma V)
end Types
end JointFoundations.FND03.Valued
