import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaClassifier

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial
universe u
namespace GeoVolumeTwo.MotYoneda.Pointed.Classifier
open Mot SSet

/-- The two-endpoint relative lifting condition, expanded from Border.Local. -/
def Expected.projectLocal : Prop :=
  ∀ (p : Vertex Spaces.{u}), Diagram.objectSpace p = 𝟙_ SSet →
  ∀ x y : Vertex (decorated p : SSet),
  ∀ ⦃T : SSet.{u+1}⦄ (U : T.Subcomplex)
    (a : (U : SSet) ⟶ Mapping Δ[1] (decorated p : SSet))
    (b : T ⟶ Mapping Δ[1] (output p : SSet)),
    a ≫ evalAt _ 1 0 = SSet.const x → a ≫ evalAt _ 1 1 = SSet.const y →
    b ≫ evalAt _ 1 0 = SSet.const ((project p).app _ x) →
    b ≫ evalAt _ 1 1 = SSet.const ((project p).app _ y) →
    a ≫ (ihom Δ[1]).map (project p) = U.ι ≫ b →
    ∃ d : T ⟶ Mapping Δ[1] (decorated p : SSet),
      d ≫ evalAt _ 1 0 = SSet.const x ∧ d ≫ evalAt _ 1 1 = SSet.const y ∧
      U.ι ≫ d = a ∧ d ≫ (ihom Δ[1]).map (project p) = b

end GeoVolumeTwo.MotYoneda.Pointed.Classifier
