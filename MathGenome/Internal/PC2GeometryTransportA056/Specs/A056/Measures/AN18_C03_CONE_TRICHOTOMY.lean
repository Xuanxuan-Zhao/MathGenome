import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ConeEvents

open MeasureTheory A056.ConeEvents
open scoped ENNReal
namespace A056

def coneTrichotomySpec : Prop :=
  ∀ {n m : ℕ}, 0 < m → m < n → ∀ {A : Set (E n)}, IsCompact A → H m A < ∞ →
    ∀ (x : E n) {δ : ℝ}, 0 < δ → ∀ V₀ : G n (n-m),
      ∀ᵐ V ∂planeLaw V₀,
        coneUpper m ((H m).restrict A) δ x (X x V) = 0 ∨
        coneUpper m ((H m).restrict A) δ x (X x V) = ∞ ∨ secondPoint A δ x V

end A056
