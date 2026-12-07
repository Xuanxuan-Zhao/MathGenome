import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeFoundations

/-- A proper quasi-finite morphism of schemes is finite (LOC07). -/
theorem isFinite_of_isProper_of_locallyQuasiFinite
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [LocallyQuasiFinite f] :
    IsFinite f :=
  IsFinite.of_isProper_of_locallyQuasiFinite f

end SchemeFoundations
