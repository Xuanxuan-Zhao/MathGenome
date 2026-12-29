import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

namespace Specs.FourVolumes.AN01

def acType := (ℝ → ℝ) → ℝ → ℝ → Prop

/-- AN-01, Definition 3.2. The ambient function is tested only on [a,b]. -/
def acValue : acType := fun F a b =>
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ (m : ℕ) (u v : Fin m → ℝ),
      (∀ j, u j < v j) →
      (∀ j, u j ∈ Set.Icc a b ∧ v j ∈ Set.Icc a b) →
      (Pairwise fun i j => Disjoint (Set.Ioo (u i) (v i)) (Set.Ioo (u j) (v j))) →
      (∑ j, (v j - u j)) < δ → (∑ j, |F (v j) - F (u j)|) < ε

def acLibraryIff : Prop :=
  ∀ {F : ℝ → ℝ} {a b : ℝ}, a ≤ b →
    (acValue F a b ↔ _root_.AbsolutelyContinuousOnInterval F a b)

end Specs.FourVolumes.AN01
