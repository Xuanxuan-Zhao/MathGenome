import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotYonedaKernel

open CategoryTheory
open scoped Simplicial
universe u
namespace GeoVolumeTwo.Mot.KernelInterface.Expected

def pointed : Prop :=
  ∀ (B : SSet.{u+1}) [B.Quasicategory], Small.{u} B.N →
    ∀ (j : B ⟶ presheaves B) (pt : Vertex Spaces.{u})
      (s : ∀ n : ℕ, B _⦋n+n+1⦌ → (Mapping Δ[1] Spaces.{u}) _⦋n⦌),
      SectionData j pt s → Under j pt s → Universal j pt s

end GeoVolumeTwo.Mot.KernelInterface.Expected
