import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.QCoh
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineModuleOperations
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.AffineModuleOperations
universe u

namespace Specs.GeoVolumeTwo.ClosedPushQc

def pushforward : Prop :=
  ∀ {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] (M : Z.Modules),
    M.IsQuasicoherent → ((Scheme.Modules.pushforward i).obj M).IsQuasicoherent

/-- The comparison is normalized on global sections and commutes with all
restriction maps, including those between principal opens. -/
def affineComparison : Prop :=
  ∀ {A B : CommRingCat.{u}} (φ : A ⟶ B),
    ∃ p : PushforwardComparisonType φ, IsPushforwardSectionsComparison φ p ∧
      ∀ (N : ModuleCat.{u} B) {U V : (Spec A).Opens} (j : V ⟶ U),
        ((Scheme.Modules.pushforward (Spec.map φ)).obj (tilde N)).presheaf.map j.op ≫
          (p.hom.app N).app V =
        (p.hom.app N).app U ≫
          (tilde ((ModuleCat.restrictScalars φ.hom).obj N)).presheaf.map j.op

end Specs.GeoVolumeTwo.ClosedPushQc
