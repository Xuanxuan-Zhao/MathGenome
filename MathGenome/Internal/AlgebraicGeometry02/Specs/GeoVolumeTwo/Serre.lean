import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs (Generates)
universe u
namespace Specs.GeoVolumeTwo.Serre
open _root_.GeoVolumeTwo

/-- One bound works for finite generation and every positive degree. -/
def eventual : Prop :=
  ∀ {S X : Scheme.{u}} [IsAffine S] [IsNoetherian S] [CompactSpace X]
    (p : X ⟶ S), ClassicallyProjective p →
    ∀ (L : LineBundle X), IsAmple L → ∀ (F : X.Modules), IsCoherent F →
      ∃ N : ℕ, ∀ n ≥ N,
        let G := tensor F (intPower L.val (Int.ofNat n))
        (∃ (k : ℕ) (s : ULift.{u} (Fin k) → Γ(G, ⊤)), Generates G s) ∧
          ∀ q : ℕ, 0 < q → IsZero ((cohomology (X := X) ⊤ q).obj G)

end Specs.GeoVolumeTwo.Serre
