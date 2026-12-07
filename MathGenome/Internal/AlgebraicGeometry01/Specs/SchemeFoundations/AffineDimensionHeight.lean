import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

namespace SchemeFoundations.Specs.AffineDimensionHeight

universe u v

/-- The Krull dimension of an affine domain over a field is the
transcendence degree of its fraction field. -/
def domainDimensionType : Prop :=
  ∀ (k : Type u) (A : Type v) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A],
    ringKrullDim A = ((Algebra.trdeg k (FractionRing A)).toENat : WithBot ℕ∞)

/-- The dimension and both terms in the height formula are finite.
The residue field carries the structural algebra induced from the base field. -/
def affineHeightType : Prop :=
  ∀ (k : Type u) (A : Type v) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (q : Ideal A) [q.IsPrime],
    ∃ d h r : ℕ,
      ringKrullDim A = (d : WithBot ℕ∞) ∧
      Algebra.trdeg k (FractionRing A) = (d : Cardinal) ∧
      q.height = (h : ℕ∞) ∧
      Algebra.trdeg k q.ResidueField = (r : Cardinal) ∧
      h + r = d

end SchemeFoundations.Specs.AffineDimensionHeight
