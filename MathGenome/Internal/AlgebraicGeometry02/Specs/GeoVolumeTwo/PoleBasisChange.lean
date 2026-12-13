import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.LineMaps
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HigherImageBaseChangeMap

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.SchemeFoundations.HigherImageBaseChangeMap (comparisonValueOnSquare)
open GeoVolumeTwo
universe u

namespace Specs.GeoVolumeTwo.PoleBasisChange

def transport : Prop :=
  ∀ {B X : Scheme.{u}} [IsAffine B] (p : X ⟶ B) [IsProper p] [Flat p]
    (M : X.Modules), SchemeFoundations.LineBundleSpecs.IsLineBundle M →
    ∀ (m : ℕ), 1 ≤ m → ∀ (v : Fin m → Γ(M, ⊤)),
    IsLocallyFreeOfRank ((Scheme.Modules.pushforward p).obj M) m →
    Function.Bijective (fun c : Fin m → Γ(B, ⊤) => ∑ i, p.appTop (c i) • v i) →
    ∀ {Y T : Scheme.{u}} [IsAffine T] {a : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ B}
      (sq : IsPullback a q p g), IsIso (comparisonValueOnSquare sq 0 M) →
    let w : Fin m → Γ((Scheme.Modules.pullback a).obj M, ⊤) := fun i => pullSection a (v i)
    Function.Bijective (fun d : Fin m → Γ(T, ⊤) => ∑ i, q.appTop (d i) • w i)

end Specs.GeoVolumeTwo.PoleBasisChange
