import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelCharacter

open Filter

namespace LocalUniformity.SpKernelCentralSpec

open SpInvariantSpec SpInterpolateSpec SpKernelSpec SpKernelCharacterSpec

universe w u v

/-- Assemble the common real flow on the filter on which the chosen reference
has a central approximation. The filter can be the restriction to the
central branch of the character alternative. -/
def centralStatement : Prop :=
  ∀ (d k m f : ℕ), ∃ C : ℕ → ℕ, (∀ j, 0 < C j) ∧
    ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R)
      (D a H HZ : ℕ) (U : ι → ℝ) (b : ℕ → ℕ)
      (ref : (i : ι) → Option ↥(A.retained i)),
      R.dimension = d → R.filtrationDegree = k → A.factorCount = f →
      IsDescentState l R A → IsSelected l A D U → StateBounds l R A b m H →
      Monotone b → 1 ≤ b 0 →
      (∀ᶠ i in l, ∃ e₀, ref i = some e₀ ∧ CentralPayload A U i e₀ a HZ) →
      CentralOutcome l R A U (fun j => C j * (1 + a + b j + SpScaleSpec.K0 D)) HZ

end LocalUniformity.SpKernelCentralSpec
