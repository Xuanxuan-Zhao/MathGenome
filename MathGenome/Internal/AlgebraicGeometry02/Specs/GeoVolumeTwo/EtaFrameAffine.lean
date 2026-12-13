import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CohBase
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaLineSections
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import Mathlib.RingTheory.Artinian.Ring

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open Specs.SchemeFoundations.RepresentableProjectivePoints
open Specs.SchemeFoundations.ProperPerfectCohomologyModel
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
universe u
namespace Specs.GeoVolumeTwo.EtaFrameAffine
open _root_.GeoVolumeTwo Specs.GeoVolumeTwo.EtaLineSections

def reduction : Prop :=
  ∀ {A B : CommRingCat.{u}} [IsArtinianRing A] [IsLocalRing A]
    [IsArtinianRing B] [IsLocalRing B] (φ : A ⟶ B),
    Function.Surjective φ.hom → IsNilpotent (RingHom.ker φ.hom) →
    ∀ (T : BaseExtension (line A).hom φ) (G : (line A).left.Modules),
    IsFiniteLocallyFree G → ∀ {F : T.scheme.Modules} (e : T.coefficient G ≅ F)
    {r : ℕ} (v : Fin r → Γ(F, ⊤)) (w : Fin r → Γ(G, ⊤)),
    (∀ j, e.hom.app ⊤ (pullSection T.projection (w j)) = v j) →
    ∀ (U : (line A).left.Opens) (V : T.scheme.Opens)
      (h : V = T.projection ⁻¹ᵁ U), IsAffineOpen U →
      let f := (T.projection.appLE U V h.le).hom
      Module.Finite Γ((line A).left,U) Γ(G,U) ∧ Module.Projective Γ((line A).left,U) Γ(G,U) ∧
      Function.Surjective f ∧ IsNilpotent (RingHom.ker f) ∧
      ∃ g : Γ(G,U) →+ Γ(F,V),
        (∀ x, g x = 0 → x ∈ RingHom.ker f • (⊤ : Submodule Γ((line A).left,U) Γ(G,U))) ∧
        (∀ (a : Γ((line A).left,U)) x, g (a • x) = f a • g x) ∧
        ∀ j, g (restrictModule le_top (w j)) = restrictModule le_top (v j)
end Specs.GeoVolumeTwo.EtaFrameAffine
