import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Valuation
import Mathlib.GroupTheory.Index
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ENat.Lattice

noncomputable section
namespace JointFoundations.FND03.Valued
universe u v
variable {K : Type u} [Field K] {L : Type v} [Field L]
variable {A : ValuationSubring K} {B : ValuationSubring L}

private theorem finiteValue_product {F : Type*} [Field F] (V : ValuationSubring F) (a b : Fˣ) :
        finiteValue V (a*b) = finiteValue V a + finiteValue V b :=
      Units.ext (map_mul V.valuation (a : F) (b : F))

/-- Bundle the induced map so its range is the actual image subgroup. -/
def valueHom {f : K →+* L} (h : IsValuedEmbedding A B f) : Gamma A →+ Gamma B :=
  AddMonoidHom.mk' (valueMap h) (by
    intro g d
    obtain ⟨x,rfl⟩ := finiteValue_surjective A g
    obtain ⟨y,rfl⟩ := finiteValue_surjective A d
    rw [← finiteValue_product, valueMap_finiteValue, map_mul, finiteValue_product, valueMap_finiteValue, valueMap_finiteValue])

variable [Algebra K L] (h : IsValuedEmbedding A B (algebraMap K L))

def ramificationIndex : ℕ := (valueHom h).range.index

def residueDegree : ℕ :=
  letI := (residueMap h).toAlgebra
  Module.finrank (Residue A) (Residue B)

def defect : ℚ :=
  (Module.finrank K L : ℚ) / (ramificationIndex h * (residueDegree h : ℚ))

def DegreeEquality : Prop :=
  Module.finrank K L = ramificationIndex h * residueDegree h

def FiniteTameConditions : Prop :=
  Nat.Coprime (ramificationIndex h) (ringExpChar (Residue A)) ∧
  (letI := (residueMap h).toAlgebra
   Algebra.IsSeparable (Residue A) (Residue B)) ∧ DegreeEquality h

/-- The valuation on each intermediate field is the restriction from L. -/
def TameExtension (i : IsValuedEmbedding A B (algebraMap K L)) : Prop :=
  Henselian A ∧ Algebra.IsAlgebraic K L ∧
  (FiniteDimensional K L → FiniteTameConditions i) ∧
  ∀ E : IntermediateField K L, E ≠ ⊤ → FiniteDimensional K E →
    ∃ hE : IsValuedEmbedding A (B.comap E.val.toRingHom) (algebraMap K E),
      FiniteTameConditions hE

/-- Algebraic extensions have representatives in the base universe. -/
def Tame (V : ValuationSubring K) : Prop :=
  Henselian V ∧ ∀ (F : Type u) [Field F] [Algebra K F] (W : ValuationSubring F)
    (i : IsValuedEmbedding V W (algebraMap K F)), Algebra.IsAlgebraic K F → TameExtension i

def Defectless (V : ValuationSubring K) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra K F] (W : ValuationSubring F)
    (i : IsValuedEmbedding V W (algebraMap K F)), FiniteDimensional K F → DegreeEquality i

def AlgebraicallyMaximal (V : ValuationSubring K) : Prop :=
  ∀ (F : Type u) [Field F] [Algebra K F] (W : ValuationSubring F)
    (i : IsValuedEmbedding V W (algebraMap K F)), Algebra.IsAlgebraic K F →
      Immediate i → Function.Surjective (algebraMap K F)

def ValuedFunctionField (_h : IsValuedEmbedding A B (algebraMap K L)) : Prop :=
  (⊤ : IntermediateField K L).FG

def rationalRank : Cardinal.{v} :=
  Module.rank ℚ (TensorProduct ℤ ℚ (Gamma B ⧸ (valueHom h).range))

def NoTranscendenceDefect : Prop :=
  letI := (residueMap h).toAlgebra
  Algebra.trdeg K L = rationalRank h + Algebra.trdeg (Residue A) (Residue B)

/-- Supremum of lengths in strict steps. Unbounded finite lengths give infinity. -/
def valuationRank (V : ValuationSubring K) : ℕ∞ :=
  ⨆ (n : ℕ) (_ : ∃ c : Fin (n+1) → AddSubgroup (Gamma V),
    StrictMono c ∧ ∀ i, Set.OrdConnected (c i : Set (Gamma V))), (n : ℕ∞)

namespace Types
def valueHomType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}, IsValuedEmbedding A B f → (Gamma A →+ Gamma B)
def ramificationIndexType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} [Algebra K L], IsValuedEmbedding A B (algebraMap K L) → ℕ
def residueDegreeType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} [Algebra K L], IsValuedEmbedding A B (algebraMap K L) → ℕ
def defectType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} [Algebra K L], IsValuedEmbedding A B (algebraMap K L) → ℚ
def DegreeEqualityType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} [Algebra K L], IsValuedEmbedding A B (algebraMap K L) → Prop
def FiniteTameConditionsType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} [Algebra K L], IsValuedEmbedding A B (algebraMap K L) → Prop
def TameExtensionType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} [Algebra K L], IsValuedEmbedding A B (algebraMap K L) → Prop
def TameType := ∀ {K : Type u} [Field K], ValuationSubring K → Prop
def DefectlessType := ∀ {K : Type u} [Field K], ValuationSubring K → Prop
def AlgebraicallyMaximalType := ∀ {K : Type u} [Field K], ValuationSubring K → Prop
def ValuedFunctionFieldType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} [Algebra K L], IsValuedEmbedding A B (algebraMap K L) → Prop
def rationalRankType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} [Algebra K L], IsValuedEmbedding A B (algebraMap K L) → Cardinal.{v}
def NoTranscendenceDefectType := ∀ {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K} {B : ValuationSubring L} [Algebra K L], IsValuedEmbedding A B (algebraMap K L) → Prop
def valuationRankType := ∀ {K : Type u} [Field K], ValuationSubring K → ℕ∞
def tame_defectlessType := ∀ {K : Type u} [Field K] {V : ValuationSubring K}, Tame V → Defectless V
end Types
end JointFoundations.FND03.Valued
