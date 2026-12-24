import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Jordan
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.LoopModels

open Set Filter
open scoped Topology unitInterval

namespace YeChenII.HiPolygonSpec

/-- A path made of finitely many affine pieces, with arbitrary breakpoint times. -/
def IsPiecewiseAffine {U : Set ℂ} {a b : U} (p : Path a b) : Prop :=
  ∃ E : Set I, E.Finite ∧ ∀ t ∉ E, ∃ m c : ℂ,
    ∀ᶠ s in 𝓝 t, (p s : ℂ) = (s : ℝ) • m + c

/-- A plane domain that contains the bounded side of each simple polygonal
loop is simply connected. The bounded side is the spherical Jordan side
opposite infinity, read in the finite plane chart. -/
def simplyConnected_of_polygonalFill_type : Prop :=
  ∀ (U : Set ℂ), DiskSpec.IsDomain U →
    (∀ (u : U) (p : Path u u), IsPiecewiseAffine p → InjOn p (Iio 1) →
      ∀ A B : Set DiskSpec.S,
        RegularJordanSpec.JordanSides (range (fun t => DiskSpec.sphereFinite (p t : ℂ))) A B →
        DiskSpec.sphereInfty ∈ B → DiskSpec.sphereFinite ⁻¹' A ⊆ U) →
    IsSimplyConnected U

end YeChenII.HiPolygonSpec
