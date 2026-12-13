import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RelSpec
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.QuasiCoherentAffineTest
universe u

namespace Specs.GeoVolumeTwo.EtaIntegralAlgebras

def finiteColimit : Prop :=
  ∀ (S : Scheme.{u}) [IsNoetherian S] (C : QCAlgebra S),
    (∀ U, IsAffineOpen U → (algebraSections C.obj U).hom.hom.IsIntegral) →
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I)
      (A : I ⥤ AlgebraSheaf S) (v : Cocone A),
      Nonempty (IsColimit v) ∧ v.pt = C.obj ∧
      ∀ i, ∃ B : QCAlgebra S, B.obj = A.obj i ∧
        ∀ U, IsAffineOpen U →
          letI := (algebraSections B.obj U).hom.hom.toAlgebra
          Module.Finite Γ(S, U) (algebraSections B.obj U).right

end Specs.GeoVolumeTwo.EtaIntegralAlgebras
