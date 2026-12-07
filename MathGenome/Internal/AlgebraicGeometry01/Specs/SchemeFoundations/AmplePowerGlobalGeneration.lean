import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.LineBundles

open AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.AmplePowerGlobalGeneration

open _root_.SchemeFoundations.LineBundleSpecs

/-- On a quasi-compact scheme, every sufficiently large tensor power of an ample
line bundle admits a finite family of global sections whose evaluation is epic. -/
def EventualGlobalGeneration : Prop :=
  ∀ (X : Scheme.{u}) [CompactSpace X] (L : LineBundle X), IsAmple L →
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∃ (k : ℕ) (s : ULift.{u} (Fin k) → Section (tensorPower L.val m) ⊤),
        Generates (tensorPower L.val m) s

end Specs.SchemeFoundations.AmplePowerGlobalGeneration
