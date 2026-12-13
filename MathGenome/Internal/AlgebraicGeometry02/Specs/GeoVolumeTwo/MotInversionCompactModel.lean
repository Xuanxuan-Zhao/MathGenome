import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotExtension
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotInverse

open CategoryTheory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.InversionCompactModel
open Motivic Pointed CompactSmash Extension

def Expected.compactModel : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k) (p : Pointed.Construction M),
    Result p → MonoidalExtension p.sm →
    ∀ (C : Extension.SM.{u}) (e : base C ⟶ category p), Extension.Tensor C p.sm e →
    ∀ T : Vertex (category p), Compact.{u+1,u} T →
    ∃ (A : Vertex Inverse.SM.{u}) (t0 : Vertex (Inverse.Ob A.val)),
      ∀ (Z : Vertex Inverse.SM.{u}) (z : SSet.Edge A Z)
        (K B : Extension.SM.{u}) (a : SSet.Edge (Named K.val) (Named B.val)),
        Inverse.Raises.{u,u+1} (z.map Inverse.inc).edge a.edge →
        ∀ d : SSet.uliftFunctor.{u+1,u}.obj (Inverse.Ob A.val) = base K,
        let t := (eqToHom d).app _ (ULift.up t0)
        ∃ (b : Vertex (strong K C)) (k0 : base K ⟶ base C)
          (b0 : base K ⟶ (compacts (base C)).toSSet),
          Underlying b k0 ∧ CategoricalEquivalence b0 ∧
          NaturallyEquivalent k0 (b0 ≫ (compacts (base C)).ι) ∧
          Inverse.Same ((k0 ≫ e).app _ t) T ∧
          ∀ E : Extension.SM.{u}, Target E → StrongRestriction b E

end GeoVolumeTwo.Mot.InversionCompactModel
