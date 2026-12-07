import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.FiniteZariskiMainFactorization

/-- The finite factorization of a separated quasi-finite morphism over a qcqs base. -/
def finite_factorization : Prop :=
  ∀ (X S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (f : X ⟶ S)
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [LocallyQuasiFinite f],
    ∃ (T : Scheme.{u}) (j : X ⟶ T) (p : T ⟶ S),
      j ≫ p = f ∧ IsOpenImmersion j ∧ QuasiCompact j ∧ IsFinite p

end Specs.SchemeFoundations.FiniteZariskiMainFactorization
