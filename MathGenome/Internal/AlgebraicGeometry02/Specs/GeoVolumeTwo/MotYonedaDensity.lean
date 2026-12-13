import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaEmbedding

open CategoryTheory
noncomputable section
universe u v
namespace GeoVolumeTwo.Mot.Density
open Diagram Embedding

variable {A C : SSet.{v}}
def dense (j : A ⟶ C) : Prop :=
  ∀ X : Vertex C, ∃ (J : SSet.{v}), Small.{u} J.N ∧ J.Quasicategory ∧
    ∃ t : J ⟶ paths j (SSet.const X), CategoricalEquivalence t ∧
      ∃ c : Vertex (cocones (t ≫ first _ _ ≫ j)),
        c.val.1 = X ∧ legs _ c = t ≫ second _ _ ∧ IsColimit _ c

def Expected.density : Prop :=
  ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
    ∀ j : B ⟶ presheaves B, represents j → fullyFaithful j → dense.{u,u+1} j

end GeoVolumeTwo.Mot.Density
