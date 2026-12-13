import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.TwistTrace
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FiniteLocallyFreeDualTensor
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

noncomputable section
open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.AmbientProjectiveTraceDuality

universe u

namespace GeoVolumeTwo.ProjectiveSheafExt

abbrev sheafExt {X : Scheme.{u}} (F : X.Modules) [(internalHomFunctor F).Additive]
    (V : X.Modules) (q : ℕ) := ((internalHomFunctor F).rightDerived q).obj V

end GeoVolumeTwo.ProjectiveSheafExt

namespace Specs.GeoVolumeTwo.ProjectiveSheafExt
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.ProjectiveSheafExt

def additive : Prop :=
  ∀ {X : Scheme.{u}} (F : X.Modules), (internalHomFunctor F).Additive

def result : Prop :=
  ∀ (S : CommRingCat.{u}) [IsRegularLocalRing S] (N : ℕ) (M : ProjectiveComparison S N)
    (F : (P M.p).Modules) [h : (internalHomFunctor F).Additive], IsCoherent F →
    ∀ q : ℕ, IsCoherent (sheafExt F (CanonicalTwist M) q) ∧ ∀ y : P M.p,
      Nonempty (ModuleStalk (sheafExt F (CanonicalTwist M) q) y ≃ₗ[StalkRing y]
        Abelian.Ext.{u} (ModuleCat.of (StalkRing y) (ModuleStalk F y))
          (ModuleCat.of (StalkRing y) (StalkRing y)) q)

end Specs.GeoVolumeTwo.ProjectiveSheafExt
