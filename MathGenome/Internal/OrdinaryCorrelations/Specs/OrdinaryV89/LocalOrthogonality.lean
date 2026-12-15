import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms

open Filter
open scoped Topology

namespace OrdinaryV89.LocalOrthogonalitySpec

open LocalUniformity

/-- The normalized local integral tends to zero uniformly above any prescribed
diverging lower cutoff for the real interval length. -/
def localOrthogonalityStatement.{u,v} : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b → D b →
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable B F →
      ∀ L : ℝ → ℝ, Tendsto L atTop atTop → (∀ᶠ X in atTop, L X ≤ X) →
        Tendsto (fun X => sSup ((fun H => AtomSpec.localUniformity F b X H / (X * H)) ''
          Set.Icc (L X) X)) atTop (𝓝 0)

/-- The same uniform estimate with a fixed bounded periodic weight. -/
def periodicLocalOrthogonalityStatement.{u,v} : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b → D b →
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
      AtomSpec.IsFixedObservable B F →
      ∀ w : ArithmeticSequence, BoundedPeriodic w →
        ∀ L : ℝ → ℝ, Tendsto L atTop atTop → (∀ᶠ X in atTop, L X ≤ X) →
          Tendsto (fun X => sSup ((fun H =>
            AtomSpec.localUniformity F (fun n => b n * w n) X H / (X * H)) ''
            Set.Icc (L X) X)) atTop (𝓝 0)

/-- Strong aperiodicity implies the joint real-cutoff, integer-length test (U). -/
def distanceImpliesUniformityStatement : Prop :=
  ∀ (b : ArithmeticSequence), OneBounded b → Multiplicative b → D b → U b

end OrdinaryV89.LocalOrthogonalitySpec
