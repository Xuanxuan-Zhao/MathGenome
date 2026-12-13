import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCompactSmash
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaFreeReduction

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial
noncomputable section
universe u
namespace GeoVolumeTwo.Mot.CompactInclusion
open Motivic Pointed CompactSmash MotYonedaFree MotYonedaFree.Transport

/-- The strong map on diagrams evaluates to the inclusion of the full
subcategory of compact objects, up to the specified equivalences. -/
def Realizes {C : SSet.{u+1}} {F : SymmetricMonoidal.{u+1}}
    (e : value F.val 1 ⟶ C) {B : SymmetricMonoidal.{u+1}}
    (i : Vertex (mappingSpace (Named B.val) (Named F.val)))
    (a : value B.val 1 ⟶ value F.val 1)
    (b : value B.val 1 ⟶ (fullPart C (Compact.{u+1,u}) : SSet)) : Prop :=
  (let z := SSet.yonedaEquiv (unname i.val.2 ≫ Diagram.evaluate Categories (nerveEquiv.symm ⟨1⟩))
   ∃ (h₀ : (z.ob 0).val = value B.val 1) (h₁ : (z.ob 1).val = value F.val 1),
     eqToHom h₀.symm ≫ edgeFunctor z ≫ eqToHom h₁ = a) ∧
  CategoricalEquivalence b ∧
  NaturallyEquivalent (a ≫ e) (b ≫ (fullPart C (Compact.{u+1,u})).ι)

def Expected.inclusion : Prop :=
  ∀ (k : Type u) [Field k] (M : Model k) (p : Construction M), Result p →
    ∀ (F : SymmetricMonoidal.{u+1}) (e : value F.val 1 ⟶ category p),
    CategoricalEquivalence e →
    NaturallyEquivalent (foldMap F.val ≫ e)
      (lift (projection F.val 2 0 ≫ e) (projection F.val 2 1 ≫ e) ≫ p.sm) →
    ∃ (B : SymmetricMonoidal.{u+1})
      (i : Vertex (mappingSpace (Named B.val) (Named F.val)))
      (a : value B.val 1 ⟶ value F.val 1)
      (b : value B.val 1 ⟶ (fullPart (category p) (Compact.{u+1,u}) : SSet)),
      Realizes (F := F) (B := B) e i a b

end GeoVolumeTwo.Mot.CompactInclusion
