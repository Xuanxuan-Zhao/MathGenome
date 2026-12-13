import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveRR
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.CurveModel
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Serre

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.IntegralSchemeNormalization (fromNormalization)
open SchemeFoundations.LineBundleSpecs (IsLineBundle)
universe u

namespace GeoVolumeTwo

/-- Test on each irreducible component with its reduced induced structure,
using any presentation of that structure as an integral closed subscheme. -/
def PositiveOnNormalizedComponents {k : Type u} [Field k] {E : Scheme.{u}}
    (p : E ⟶ Spec (.of k)) (M : LineBundle E) : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] (i : C ⟶ E) [IsClosedImmersion i],
    Set.range i ∈ irreducibleComponents E →
    let ν := fromNormalization C ≫ i
    ∃ h : IsLineBundle ((modulePullback ν).obj M.val),
      0 < lineBundleDegree (ν ≫ p) ⟨_, h⟩

end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.CurveThickening
open _root_.GeoVolumeTwo

/-- SUR07, lines 366–404. The vanishing applies to any projective
pure curve, without a choice of ambient surface. -/
def vanishing : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {E : Scheme.{u}}
    (p : E ⟶ Spec (.of k)), IsProjectiveCurve p →
    ∀ M : LineBundle E, PositiveOnNormalizedComponents p M →
    ∀ F : E.Modules, IsCoherent F →
      ∃ N : ℕ, ∀ m ≥ N, IsZero ((cohomology (X := E) ⊤ 1).obj
        (tensor F (intPower M.val (Int.ofNat m))))

end Specs.GeoVolumeTwo.CurveThickening
