import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Tame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Values

namespace JointFoundations.FND03.Valued.Laws
universe u v w i j

def product_values : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L))
    {I : Type i} {J : Type j} [Fintype I] [Fintype J] (x : I → Lˣ) (y : J → B),
    Function.Injective (fun a => (↑(finiteValue B (x a)) : Gamma B ⧸ (valueHom h).range)) →
    (letI := (residueMap h).toAlgebra
     LinearIndependent (Residue A) (fun b => IsLocalRing.residue B (y b))) →
    ∀ c : I → J → K,
      IsLeast (Set.range (fun p : I × J =>
        value B (algebraMap K L (c p.1 p.2) * ((x p.1 : L) * (y p.2 : L))))) 
        (value B (∑ a, ∑ b, algebraMap K L (c a b) * ((x a : L) * (y b : L)))) ∨
      IsEmpty (I × J)

def fundamental_inequality : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)), FiniteDimensional K L →
    (valueHom h).range.FiniteIndex ∧
    (letI := (residueMap h).toAlgebra
     FiniteDimensional (Residue A) (Residue B)) ∧
    ramificationIndex h * residueDegree h ≤ Module.finrank K L

def tower_degrees : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] {M : Type w} [Field M]
    [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    {A : ValuationSubring K} {B : ValuationSubring L} {C : ValuationSubring M}
    (h : IsValuedEmbedding A B (algebraMap K L))
    (k : IsValuedEmbedding B C (algebraMap L M))
    (l : IsValuedEmbedding A C (algebraMap K M)),
    FiniteDimensional K L → FiniteDimensional L M →
    ramificationIndex l = ramificationIndex h * ramificationIndex k ∧
    residueDegree l = residueDegree h * residueDegree k ∧
    defect l = defect h * defect k

def defectless_finite : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) → FiniteDimensional K L →
    Henselian A → Defectless A → Defectless B

def tame_finite : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) → FiniteDimensional K L →
    Tame A → Tame B

end JointFoundations.FND03.Valued.Laws
