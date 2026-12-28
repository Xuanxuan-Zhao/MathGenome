import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.AlgebraicValues
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Tame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.C05_02

noncomputable section
namespace JointFoundations.FND03.Valued
open JointFoundations.FND07 C05_01 C05_02
universe u v
variable {K : Type u} [Field K] {L : Type v} [Field L]

def Composite (A W : ValuationSubring K) (U : ValuationSubring (Residue W)) : Prop :=
  ∀ x : K, x ∈ A ↔ x ∈ W ∧ residue W x ∈ U

structure Stages (W : ValuationSubring K) (U : ValuationSubring (Residue W))
    (f : K →+* L) where
  coarse : ValuationSubring L
  first : IsValuedEmbedding W coarse f
  induced : ValuationSubring (Residue coarse)
  second : IsValuedEmbedding U induced (residueMap first)

namespace Laws

def coarsen : Prop :=
  ∀ {K : Type u} [Field K] (A : ValuationSubring K) (D : AddSubgroup (Gamma A)),
    ConvexSubgroup (· ≤ ·) D →
    ∃ W : ValuationSubring K, A ≤ W ∧
      ∃ e : (Gamma A ⧸ D) ≃+ Gamma W,
        (∀ x y, rel (imageCone (· ≤ ·) D) x y ↔ e x ≤ e y) ∧
        ∀ x : Kˣ, e (QuotientAddGroup.mk' D (finiteValue A x)) = finiteValue W x

def induce : Prop :=
  ∀ {K : Type u} [Field K] (A W : ValuationSubring K), A ≤ W →
    ∃! U, Composite A W U

def compose : Prop :=
  ∀ {K : Type u} [Field K] (W : ValuationSubring K) (U : ValuationSubring (Residue W)),
    ∃! A, Composite A W U

def compositionValues : Prop :=
  ∀ {K : Type u} [Field K] {A W : ValuationSubring K} {U : ValuationSubring (Residue W)},
    Composite A W U →
    ∃ (p : Gamma A →+ Gamma W) (i : Gamma U →+ Gamma A),
      Function.Surjective p ∧ Monotone p ∧ StrictMono i ∧ i.range = p.ker ∧
      ConvexSubgroup (· ≤ ·) p.ker ∧
      (∀ x : Kˣ, p (finiteValue A x) = finiteValue W x) ∧
      ∀ (x : Kˣ) (y : (Residue W)ˣ), residue W x = y →
        i (finiteValue U y) = finiteValue A x

def prolongations : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    {A W : ValuationSubring K} {U : ValuationSubring (Residue W)}, Composite A W U →
    (∀ B : ValuationSubring L, IsValuedEmbedding A B (algebraMap K L) →
      ∃! s : Stages W U (algebraMap K L), Composite B s.coarse s.induced) ∧
    (∀ s : Stages W U (algebraMap K L),
      ∃! B, IsValuedEmbedding A B (algebraMap K L) ∧ Composite B s.coarse s.induced) ∧
    ∀ {B : ValuationSubring L} (h : IsValuedEmbedding A B (algebraMap K L))
      (s : Stages W U (algebraMap K L)), Composite B s.coarse s.induced →
      ∀ x : Lˣ, finiteValue s.coarse x = 0 ↔
        ∃ n : ℕ, 0 < n ∧ ∃ y : Kˣ, finiteValue W y = 0 ∧
          n • finiteValue B x = valueMap h (finiteValue A y)

def compositionIndex : Prop :=
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [FiniteDimensional K L]
    {A W : ValuationSubring K} {U : ValuationSubring (Residue W)} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)) (s : Stages W U (algebraMap K L)),
    Composite A W U → Composite B s.coarse s.induced →
    letI := (residueMap s.first).toAlgebra
    ramificationIndex h = ramificationIndex s.first * ramificationIndex s.second

end Laws
end JointFoundations.FND03.Valued
