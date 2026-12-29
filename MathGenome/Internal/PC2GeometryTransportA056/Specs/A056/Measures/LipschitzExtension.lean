import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

open scoped NNReal
namespace A056.LipschitzExtensionSpec

def extendScalar : Prop :=
  ∀ {m : ℕ} {s : Set (E m)} {L : ℝ≥0} {f : E m → ℝ}, LipschitzOnWith L f s →
    ∃ g : E m → ℝ, LipschitzWith L g ∧ Set.EqOn g f s ∧
      (s = ∅ → g = 0) ∧
      (s.Nonempty → ∀ x : E m, BddBelow (Set.range fun a : s => f a + L * dist x a) ∧
        g x = ⨅ a : s, f a + L * dist x a)

def extendVector : Prop :=
  ∀ {m n : ℕ} {s : Set (E m)} {L : ℝ≥0} {f : E m → E n}, LipschitzOnWith L f s →
    ∃ g : E m → E n, LipschitzWith (NNReal.sqrt n * L) g ∧ Set.EqOn g f s ∧
      (s = ∅ → g = 0) ∧
      ∀ i : Fin n, LipschitzWith L (fun x => g x i) ∧
        (s.Nonempty → ∀ x : E m, g x i = ⨅ a : s, f a i + L * dist x a)

end A056.LipschitzExtensionSpec
