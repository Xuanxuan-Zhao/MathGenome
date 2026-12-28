import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.EvenDescent

open Filter Set D12Complex D12Complex.Surfaces D12Complex.TorusSurface
open scoped Topology
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch07.LocalQuotientsArithmetic.Objects (fill)

namespace Specs.FourVolumeAnalysis.AN04.D02_03

def RationalMap (G : RiemannSphere → RiemannSphere) : Prop :=
  ScalarMeromorphicOnSphere univ G ∧
    ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
      (∀ z : ℂ, G (sphereFinite z) = fill (fun w => P.eval w / Q.eval w) z) ∧
      G sphereInfty = fill (fun w => P.eval w⁻¹ / Q.eval w⁻¹) 0

/-- Equality of meromorphic germs on the universal cover, at every lift. -/
def Represents (a b : ℂ) (f : Torus a b → RiemannSphere)
    (A B : RiemannSphere → RiemannSphere) : Prop :=
  let W := weierstrassP a b
  ∀ z : ℂ, scalarFinitePart (f ∘ projection a b) =ᶠ[𝓝[≠] z]
    fun w => finiteCoordinate (A (fill W w)) + deriv W w * finiteCoordinate (B (fill W w))

def field_type : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a,b] →
    ∀ d : ℝ, Separation a b d → ∀ S : RiemannSurface (Torus a b),
    S.atlas = quotientAtlas a b d →
    ∀ f : Torus a b → RiemannSphere, ScalarMeromorphic S f →
    ∃ A B : RiemannSphere → RiemannSphere,
      RationalMap A ∧ RationalMap B ∧ Represents a b f A B ∧
      (∀ C D, RationalMap C → RationalMap D → Represents a b f C D → C = A ∧ D = B) ∧
      (f = (fun _ => sphereFinite 0) →
        A = (fun _ => sphereFinite 0) ∧ B = (fun _ => sphereFinite 0))

end Specs.FourVolumeAnalysis.AN04.D02_03
