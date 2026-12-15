import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SpectralGroup
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpKernelCharacter

open Filter

namespace OrdinaryV89.SpectralKernelSpec

open LocalUniformity SpInvariantSpec SpInterpolateSpec SpGapsSpec SpKernelSpec
  SpKernelCharacterSpec

universe w u v

/-- The character alternative for the selected descent state at the adopted width. -/
def kernelCharacterStatement : Prop :=
  ∀ (d k : ℕ), ∃ C : ℕ, 0 < C ∧
    ∀ (D b H : ℕ) (K : ℝ), 1 ≤ D → 1 ≤ K →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R) (U : ι → ℝ),
      R.dimension = d → R.filtrationDegree = k →
      IsDescentState l R A →
      SpScaleSpec.GramRequirement l D OrdinaryV89.delta0 (logScale R) R.primeScale →
      (∀ᶠ i in l,
        IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
          (A.center i) (A.sign i) (U i) (A.retained i) ∧
        (∃ e, HasLieDimension R i (A.subgroup i) (e + 1)) ∧
        (R.basis i).structureConstantsHeightAtMost (logScale R i ^ b) ∧
        (R.basis i).subgroupHeightAtMost (A.subgroup i) (logScale R i ^ b)) →
      ReferenceBounds l A U b H →
      let b' := C * (1 + b + SpScaleSpec.a0 D + SpScaleSpec.A1 D)
      let H' := C * (1 + H)
      ∃ I : Set ι, ∃ ref : (i : ι) → Option ↥(A.retained i),
        (∀ᶠ i in l ⊓ 𝓟 I, ∃ e₀, ref i = some e₀ ∧ CentralPayload A U i e₀ b' H') ∧
        (∀ᶠ i in l ⊓ 𝓟 Iᶜ, ∃ e₀, ref i = some e₀ ∧ KernelPayload A U i e₀ b' K₁ K₂)

/-- One descent step at the adopted width, with structural control budgets. -/
def kernelDescentStatement : Prop :=
  ∀ (d k m f : ℕ), ∃ C : ℕ → ℕ, (∀ j, 0 < C j) ∧
    ∀ (D : ℕ) (b : ℕ → ℕ) (H : ℕ) (K : ℝ),
      1 ≤ D → Monotone b → 1 ≤ b 0 → 1 ≤ K →
    ∃ ρ K₁ K₂ : ℝ, 0 < ρ ∧ 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type w} (l : Filter ι) (R : RootData.{w,u,v} ι) (A : DescentData R) (U : ι → ℝ),
      R.dimension = d → R.filtrationDegree = k → A.factorCount = f →
      IsDescentState l R A → StateBounds l R A b m H →
      SpScaleSpec.GramRequirement l D OrdinaryV89.delta0 (logScale R) R.primeScale →
      (∀ᶠ i in l,
        IsCharacterTestList D K (R.scale i) (R.primeScale i) (R.radius i) (R.positions i)
          (A.center i) (A.sign i) (U i) (A.retained i) ∧
        ∃ e, HasLieDimension R i (A.subgroup i) (e + 1)) →
      let b' := fun j => C j * (1 + b j + SpScaleSpec.a0 D + SpScaleSpec.A1 D + SpScaleSpec.K0 D)
      let H' := C 0 * (1 + H)
      ∃ I : Set ι,
        CentralOutcome (l ⊓ 𝓟 I) R A U b' H' ∧
        KernelOutcome (l ⊓ 𝓟 Iᶜ) R A U b' (C 0 * (m + 1)) H' ρ K₁ K₂

end OrdinaryV89.SpectralKernelSpec
