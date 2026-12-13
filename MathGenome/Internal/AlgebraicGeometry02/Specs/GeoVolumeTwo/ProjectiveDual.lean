import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.TraceDualityForLineBundles

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations
open RelativeDifferentialSheaf (relativeDifferentialForms)
universe u
noncomputable section

namespace Specs.GeoVolumeTwo.ProjectiveDual
open _root_.GeoVolumeTwo

/-- The normalized trace at one, with its ordered evaluation cup formula
and perfect pairings for all lines simultaneously. -/
def traceDuality : Prop :=
  TraceDualityForLineBundles.TraceDualityStatement.{u}

/-- Natural degree form for the cohomology functor of this volume.
The dimension bound applies in particular in dimensions one and two. -/
def lineDuality : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (d : ℕ),
    ClassicallyProjective p → topologicalKrullDim X = (d : WithBot ℕ∞) →
    ∀ L : LineBundle X,
      (∀ i : ℕ, i ≤ d →
        Nonempty (Module.Dual k ((baseCohomology p ⊤ i).obj L.val) ≃ₗ[k]
          (baseCohomology p ⊤ (d - i)).obj
            (tensor (dual L.val) (relativeDifferentialForms p d)))) ∧
      ∀ i : ℕ, d < i → Subsingleton ((baseCohomology p ⊤ i).obj L.val)

end Specs.GeoVolumeTwo.ProjectiveDual
