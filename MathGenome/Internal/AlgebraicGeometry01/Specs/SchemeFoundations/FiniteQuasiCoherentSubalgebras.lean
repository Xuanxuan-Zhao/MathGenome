import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.QuasiCoherentAffineTest
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.Topology.QuasiSeparated

open AlgebraicGeometry CategoryTheory Opposite

universe u

namespace Specs.SchemeFoundations.FiniteQuasiCoherentSubalgebras

open QuasiCoherentAffineTest

/-- Finite approximation of an integral quasi-coherent algebra with prescribed local sections. -/
def exists_finite_subalgebra : Prop :=
  ∀ (S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] (C : QCAlgebra S),
    (∀ (U : S.Opens), IsAffineOpen U → (algebraSections C.obj U).hom.hom.IsIntegral) →
    ∀ (ι : Type u) [Finite ι] (U : ι → S.Opens) (_ : ∀ i, IsAffineOpen (U i))
      (s : ∀ i, (algebraSections C.obj (U i)).right),
    ∃ D : QCAlgebra S, ∃ incl : D.obj ⟶ C.obj,
      (∀ V : S.Opens, Function.Injective (incl.right.hom.app (op V))) ∧
      (∀ (V : S.Opens) (_ : IsAffineOpen V),
        letI := (algebraSections D.obj V).hom.hom.toAlgebra
        Module.Finite Γ(S, V) (algebraSections D.obj V).right) ∧
      ∀ i, s i ∈ Set.range (incl.right.hom.app (op (U i)))

end Specs.SchemeFoundations.FiniteQuasiCoherentSubalgebras
