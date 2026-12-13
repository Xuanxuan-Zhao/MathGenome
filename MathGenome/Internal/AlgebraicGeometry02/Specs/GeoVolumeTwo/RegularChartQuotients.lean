import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ClosedDerivedPullback
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback

open CategoryTheory AlgebraicGeometry LinearAlgebraicGroups.FlatCohomology
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf
open private moduleStalk from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
universe u
namespace Specs.GeoVolumeTwo.RegularChartQuotients

def step {Y : Scheme.{u}} (A D : CochainComplex Y.Modules ℤ) : Prop :=
  ∃ (f : A ⟶ A) (g : A ⟶ D) (w : f ≫ g = 0), (ShortComplex.mk f g w).ShortExact

def tower : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (c : ℕ)
    (L : CochainComplex X.Modules ℤ), (∀ (n : ℤ) (x : X), Projective ((moduleStalk x).obj (L.X n))) →
    ∀ B : RegularChart i c, ∃ D : CochainComplex (chartScheme B).Modules ℤ,
      Relation.ReflTransGen step ((restrictComplex B).obj L) D ∧
      Nonempty (D ≅ ((Scheme.Modules.pushforward i ⋙ chartRestriction B).mapHomologicalComplex
        (.up ℤ)).obj (((Scheme.Modules.pullback i).mapHomologicalComplex (.up ℤ)).obj L))

end Specs.GeoVolumeTwo.RegularChartQuotients
