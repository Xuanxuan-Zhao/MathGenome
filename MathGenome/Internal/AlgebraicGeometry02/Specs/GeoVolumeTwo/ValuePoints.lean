import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Tropical
import Mathlib.FieldTheory.IsAlgClosed.Basic

namespace GeoVolumeTwo.ValuePointsTypes
open Trop Toric
universe u

def divisible : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K),
    ∀ a ∈ valueGroup v, ∀ d : ℕ, 0 < d → ∃ b ∈ valueGroup v, d • b = a

def dense : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K),
    (∃ x : Kˣ, unitValue v x ≠ 0) → Dense (valueGroup v)

def residue : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K), IsAlgClosed (residueField v)

def activeClosure : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (v : RealVal K),
    (∃ x : Kˣ, unitValue v x ≠ 0) →
    ∀ {n : ℕ} (f : CoordLaurent K n), f ≠ 0 → ∀ w : Fin n → ℝ,
      w ∈ closure {y | (∀ i, y i ∈ valueGroup v) ∧ active v f y = active v f w}

end GeoVolumeTwo.ValuePointsTypes
