import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DesSites
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u v

namespace Specs.GeoVolumeTwo.DesFlatLocal

/-- For X → Y → T, the base change to Tᵢ is X ×[Y] (Y ×[T] Tᵢ) → Y ×[T] Tᵢ. -/
def detected (P : MorphismProperty Scheme.{u}) : Prop :=
  ∀ {ι : Type v} {T : Scheme.{u}} {U : ι → Scheme.{u}} (p : ∀ i, U i ⟶ T),
    Presieve.ofArrows U p ∈ _root_.GeoVolumeTwo.Descent.fpqcPrecoverage T →
    ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ T),
      P f ↔ ∀ i, P (pullback.snd f (pullback.fst g (p i)))

def properties : Prop :=
  detected.{u,v} @IsAffineHom ∧ detected.{u,v} @IsClosedImmersion ∧
  detected.{u,v} @Smooth ∧ detected.{u,v} @Etale ∧ detected.{u,v} @Surjective

end Specs.GeoVolumeTwo.DesFlatLocal
