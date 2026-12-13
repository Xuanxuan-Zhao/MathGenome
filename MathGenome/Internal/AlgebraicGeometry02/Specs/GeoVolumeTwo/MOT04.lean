import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotStable
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotAffineBundle

open CategoryTheory
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.MOT04
open Mot Mot.Extension Mot.CompactSmash Mot.Motivic MotSite

/-- The strong functor j presents suspension σ via the smash presentation e.
The last clause evaluates this same σ on freely pointed representables. -/
def Expected.stabilization : Prop :=
  ∀ (k : Type u) [Field k], ∃ (M : Model k) (p : Pointed.Construction M)
      (d : MOT03.Coordinates k) (T : Vertex (category p)),
    MOT03.Nisnevich M ∧ MOT03.Cofiber M d ∧ Stabilization.Marked p d.infinity T ∧
    ∃ (C D : SM.{u}) (e : base C ⟶ category p) (x : Vertex (base C))
      (j : Vertex (strong C D)) (F : base C ⟶ base D) (σ : category p ⟶ base D),
      Tensor C p.sm e ∧ Inverse.Same (e.app _ x) T ∧
      Presentable.{u+1,u} (base D) ∧ Day.Compatible.{u,u+1} D ∧
      (∃ z : Vertex (base D), Rotation.Zero z) ∧ Rotation.FiniteComplete (base D) ∧
      Rotation.Stable (base D) ∧ Underlying j F ∧ Relations.Preserves.{u+1,u} F ∧
      NaturallyEquivalent (e ≫ σ) F ∧ Relations.Preserves.{u+1,u} σ ∧
      Inverse.Invertible D.val (σ.app _ T) ∧ Inversion.Universal x j ∧
      ∀ {E X : Site k} (f : E ⟶ X), MotAffineBundle.Bundle (MotSite.arrow f) →
        IsIso (SSet.HomotopyCategory.homMk ((nerve.edgeMk f).map (generators p ≫ σ)))

end GeoVolumeTwo.MOT04
