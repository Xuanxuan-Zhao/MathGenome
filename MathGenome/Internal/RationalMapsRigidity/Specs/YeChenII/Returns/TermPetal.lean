import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtPetalExit
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields

open Filter Set Asymptotics
open scoped Topology

namespace YeChenII.TermPetalSpec

open DiskSpec (sphereFinite)
open RatdefsSpec (Rat ratIterate)
open CoefficientSpec (SphereCoefficient SphereRegularPatch)
open FieldsSpec (NormalizedJuliaField)
open PetalSpec (TangentReturn)

/-- The transverse scale bound for affine charts with a regular patch at zero. -/
def transverse_scale_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (f : Rat d) (μ : SphereCoefficient univ),
    NormalizedJuliaField hd f μ →
    ∀ (a : ℂ) (l : ℕ), 0 < l →
      ratIterate f l (sphereFinite a) = sphereFinite a →
      CyclesSpec.returnMultiplier f (sphereFinite a) l = 1 →
      (∀ k, 0 < k → k < l → ratIterate f k (sphereFinite a) = sphereFinite a →
        CyclesSpec.returnMultiplier f (sphereFinite a) k ≠ 1) →
      ∀ (T : ℂ → ℂ) (m : ℕ) (c : ℂ), 0 < m → c ≠ 0 → TangentReturn T m c →
        (∀ᶠ z : ℂ in 𝓝 0, ratIterate f l (sphereFinite (a + z)) =
          sphereFinite (a + T z)) →
        ∀ (x ell : ℕ → ℂ), Tendsto x atTop (𝓝 a) →
          (∀ n, ell n ≠ 0) → Tendsto ell atTop (𝓝 0) →
          ∀ D : Set ℂ, 0 ∈ D →
            SphereRegularPatch atTop (fun _ => univ)
              (fun n u => sphereFinite (x n + ell n * u)) μ D →
            ell =O[atTop] (fun n => (x n - a) ^ (m + 1))

end YeChenII.TermPetalSpec
