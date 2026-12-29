import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTHopfLax

open scoped NNReal
namespace A056.OTHopfBoundsSpec

def attained : Prop :=
  ∀ {n : ℕ} {f : E n → ℝ}, BddBelow (Set.range f) → Continuous f →
    ∀ {r : ℝ}, 0 < r → ∀ x : E n, ∃ z : E n,
      hopfLax r f x = f z + ‖x - z‖ ^ 2 / (2 * r)

def bounds : Prop :=
  ∀ {n : ℕ} {f : E n → ℝ}, BddBelow (Set.range f) →
    ∀ {r : ℝ}, 0 ≤ r → ∀ x : E n,
      (⨅ z, f z) ≤ hopfLax r f x ∧ hopfLax r f x ≤ f x

def add : Prop :=
  ∀ {n : ℕ} {f : E n → ℝ}, BddBelow (Set.range f) →
    ∀ {r s : ℝ}, 0 ≤ r → 0 ≤ s → hopfLax r (hopfLax s f) = hopfLax (r + s) f

def spatial : Prop :=
  ∀ {n : ℕ} {f : E n → ℝ}, BddBelow (Set.range f) →
    ∀ {L : ℝ≥0}, LipschitzWith L f → ∀ {r : ℝ}, 0 ≤ r → LipschitzWith L (hopfLax r f)

def temporal : Prop :=
  ∀ {n : ℕ} {f : E n → ℝ}, BddBelow (Set.range f) →
    ∀ {L : ℝ≥0}, LipschitzWith L f → ∀ x : E n,
      LipschitzOnWith (L ^ 2 / 2) (fun r => hopfLax r f x) (Set.Ici 0)

end A056.OTHopfBoundsSpec
