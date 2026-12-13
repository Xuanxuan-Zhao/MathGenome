import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSheetFieldNorm
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPic
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveDegree

open AlgebraicGeometry CategoryTheory Limits Opposite
open GeoVolumeTwo GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Torsors GeoVolumeTwo.Etale.Picard
open SchemeFoundations.DivisorSpecs (HasEquation)
open SchemeFoundations.Specs.IntegralCurves (genericStalkMap)
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace Specs.GeoVolumeTwo.EtaNormTransitions
def comparison : Prop :=
  ∀ (d : rootsDescent.{u}) (c : continuousChange.{u})
    {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}}
    [IsIntegral X] [IsLocallyNoetherian X] [IsIntegral Y] [IsLocallyNoetherian Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p], IsIntegralCurve p →
    ∀ (f : Y ⟶ X) [IsFinite f] [AlgebraicGeometry.Etale f] [IsDominant f],
    IsIntegralCurve (f ≫ p) →
    ∀ a : (direct AddCommGrpCat.{u} c f).obj (Gm d Y) ⟶ Gm d X, RespectsFieldNorm d c f a →
    ∀ (D : CartierDiv Y) (E : CartierDiv X) (O : X → X.Opens),
    (∀ x, x ∈ O x) →
    ∀ (g : X → Y.functionFieldˣ) (b : X → X.functionFieldˣ),
    (∀ x, HasEquation D (f ⁻¹ᵁ O x) (g x)) →
    (∀ x, HasEquation E (O x) (b x)) →
    (letI := (genericStalkMap f).hom.toAlgebra
     ∀ x, (b x).val = Algebra.norm X.functionField (g x).val) →
    ∀ (L : LineBundle Y) (M : LineBundle X), Nonempty (associatedModule D ≅ L.val) →
      Nonempty (associatedModule E ≅ M.val) →
      ∀ (P : Torsor (Gm d Y)) (Q' : Torsor (Gm d X)), Bases P L → Bases Q' M →
        ∃ (ι : Type u) (V : ι → Over (topObj X)) (_ : Cech.Covers V),
        let V' : ι → Over (topObj Y) := fun j =>
          Over.mk ((change f).map (V j).hom ≫ (Slice.overIdentity f).hom)
        ∃ (s : ∀ j, Pts P (V' j).left) (t : ∀ j, Pts Q' (V j).left),
          ∀ i j (W : X.Etale) (r : W ⟶ (V i).left) (q : W ⟶ (V j).left),
            a.hom.app (op W) (difference P V' s i j ((change f).obj W)
              ((change f).map r) ((change f).map q)) = difference Q' V t i j W r q
end Specs.GeoVolumeTwo.EtaNormTransitions
