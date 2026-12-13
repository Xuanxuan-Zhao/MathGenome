import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveThickening
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierDivisorRestrictionSequences

open AlgebraicGeometry CategoryTheory Opposite
open SchemeFoundations.LineBundleSpecs (GloballyGenerated IsLineBundle Section tensorSection
  tensorPower unit restrictSection)
open SchemeFoundations.DivisorSpecs (FractionalSection fractionalValue toAssociatedModule)
open Specs.SchemeFoundations.CartierDivisorRestrictionSequences
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)

universe u
namespace Specs.GeoVolumeTwo.SurfaceGeneration
open _root_.GeoVolumeTwo

/-- The transition is multiplication by the canonical section. We use
O ⊗ L^j for its source, as in the Cartier restriction sequence. -/
def generation : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X E : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    schemeDimension X = 2 → ∀ (i : E ⟶ X) [IsClosedImmersion i] [Nonempty E]
    (hI : IsEffectiveCartier i.ker) (D : CartierDiv X),
    RepresentsEffective ⟨i.ker, hI⟩ D →
    let L := associatedModule D
    let M := (modulePullback i).obj L
    ∀ hM : IsLineBundle M, PositiveOnNormalizedComponents (i ≫ p) ⟨M,hM⟩ →
    ∃ s : FractionalSection D ⊤, (∀ x, fractionalValue s x = 1) ∧
      let t : Section L ⊤ := (toAssociatedModule D).app (op ⊤) s
      let T := twist (unit X) D
      ∃ N : ℕ, ∀ j ≥ N,
        GloballyGenerated (tensorPower M (j+1)) ∧
        (∃ f : T j ⟶ T (j+1),
          (∀ (U : X.Opens) (a : Section (unit X) U) (b : Section (tensorPower L j) U),
            f.app U (tensorSection _ _ U a b) =
              tensorSection _ _ U a (tensorSection _ _ U b (restrictSection (homOfLE le_top) t))) ∧
          IsIso ((baseCohomology p ⊤ 1).map f)) ∧
        Function.Surjective (pullSection i (M := tensorPower L (j+1)) (V := ⊤)) ∧
        GloballyGenerated (tensorPower L (j+1))

end Specs.GeoVolumeTwo.SurfaceGeneration
