import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Branching
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch07.SphereRationality

open D12Complex D12Complex.Surfaces D12Complex.TorusSurface
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch07.LocalQuotientsArithmetic.Objects (fill)

namespace Specs.FourVolumeAnalysis.AN04.EvenDescent

def descent_type : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
    ∀ d : ℝ, Separation a b d → ∀ S : RiemannSurface (Torus a b),
    S.atlas = quotientAtlas a b d →
    ∃ F : Torus a b → RiemannSphere,
      (∀ z ∉ lattice a b, F (projection a b z) = sphereFinite (weierstrassP a b z)) ∧
      (∀ q, F q = sphereInfty ↔ q = 0) ∧ Function.Surjective F ∧
      ∀ g : Torus a b → RiemannSphere, ScalarMeromorphic S g →
        (∀ q, g (-q) = g q) →
        ∃ G : RiemannSphere → RiemannSphere, g = G ∘ F ∧
          ScalarMeromorphicOnSphere Set.univ G ∧
          ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧
            (∀ z : ℂ, G (sphereFinite z) = fill (fun w => P.eval w / Q.eval w) z) ∧
            G sphereInfty = fill (fun w => P.eval w⁻¹ / Q.eval w⁻¹) 0

end Specs.FourVolumeAnalysis.AN04.EvenDescent
