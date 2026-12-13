import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart)
universe u
namespace Specs.GeoVolumeTwo.ClosedDerivedPullback
attribute [local instance] HasDerivedCategory.standard

/-- The ambient left adjoint and its computation by functorial resolution. -/
def existsPullback : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ),
    (∀ z : Z, ∃ B : RegularChart i c, i z ∈ B.U.1) →
    ∀ [PreservesFiniteColimits (Scheme.Modules.pushforward i)],
    ∃ P : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules,
      Nonempty (P ⊣ (Scheme.Modules.pushforward i).mapDerivedCategory) ∧
      ∃ (R : CochainComplex X.Modules ℤ ⥤ CochainComplex X.Modules ℤ)
        (ε : R ⟶ 𝟭 _), (∀ K, QuasiIso (ε.app K)) ∧
        Nonempty (DerivedCategory.Q ⋙ P ≅
          R ⋙ (Scheme.Modules.pullback i).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q)
end Specs.GeoVolumeTwo.ClosedDerivedPullback
