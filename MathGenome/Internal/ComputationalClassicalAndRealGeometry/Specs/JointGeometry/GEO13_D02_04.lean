import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C05_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CompactEuler
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_LocalEuler
import Mathlib.Analysis.Real.Sqrt

namespace Specs.JointGeometry.GEO13_D02_04

open Set
open _root_.JointGeometry.OrderedRing
open GEO13_EulerIntegral (eulerCharacteristic)

noncomputable section

/-- The intersection of the set with the Euclidean sphere centered at the base point. -/
def radialLink {n : ℕ} (X : Set (Fin n → ℝ)) (a : Fin n → ℝ) (r : ℝ) :
    Set (Fin n → ℝ) :=
  X ∩ {x | Real.sqrt (∑ j, (x j - a j)^2) = r}

def RadialLinkType := ∀ {n : ℕ}, Set (Fin n → ℝ) → (Fin n → ℝ) → ℝ → Set (Fin n → ℝ)

def compatibleLinksStatement : Prop :=
  ∀ {n k : ℕ} (X : Set (Fin n → ℝ)) (a : Fin n → ℝ),
    IsClosed X → IsSemialgebraic X → a ∈ X →
    ∀ A : Fin k → Set (Fin n → ℝ), (∀ i, IsSemialgebraic (A i)) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ r s : ℝ, 0 < r → r < ε → 0 < s → s < ε →
        ∃ e : radialLink X a r ≃ₜ radialLink X a s,
          IsSemialgebraicMap (fun x => (e x).val) ∧
          ∀ i x, x.val ∈ A i ↔ (e x).val ∈ A i

def germInvariantStatement : Prop :=
  ∀ {n m : ℕ} (X : Set (Fin n → ℝ)) (Y : Set (Fin m → ℝ)),
    IsClosed X → IsSemialgebraic X → IsClosed Y → IsSemialgebraic Y →
    ∀ (a : X) (b : Y) (U : Set X) (V : Set Y)
      (ha : a ∈ interior U) (hb : b ∈ interior V) (e : U ≃ₜ V),
      e ⟨a, interior_subset ha⟩ = ⟨b, interior_subset hb⟩ →
      ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧
        ∀ r s : ℝ, 0 < r → r < ε → 0 < s → s < δ →
          eulerCharacteristic (radialLink X a.val r) =
            eulerCharacteristic (radialLink Y b.val s)

end

end Specs.JointGeometry.GEO13_D02_04
