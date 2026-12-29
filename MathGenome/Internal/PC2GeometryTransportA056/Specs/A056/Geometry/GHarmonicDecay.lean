import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonics

noncomputable section
namespace A056.Geometry.GHarmonicDecaySpec

def odd_zero : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {h Y : UnitSphere n → ℝ}, SphereSmooth h → SphereEven h →
    ∀ {l : ℕ}, Odd l → IsHarmonicProjection l h Y → Y = 0

def expansion : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {h : UnitSphere n → ℝ}, SphereSmooth h →
    ∀ Y : ℕ → UnitSphere n → ℝ, (∀ l, IsHarmonicProjection l h (Y l)) →
    ∀ u, HasSum (fun l => Y l u) (h u)

/-- Uniform absolute majorants for every word in the spanning rotation fields,
including the empty word, and identification of the differentiated series. -/
def rescaled : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {h : UnitSphere n → ℝ}, SphereSmooth h →
    ∀ Y : ℕ → UnitSphere n → ℝ, (∀ l, IsHarmonicProjection l h (Y l)) →
    ∀ a : ℕ → ℝ, (∃ (C : ℝ) (d : ℕ), ∀ l : ℕ, |a l| ≤ C * (1 + (l : ℝ))^d) →
    let f := fun l => a l • Y l
    let g := fun u => ∑' l, f l u
    SphereSmooth g ∧ ∀ L : List (Fin n × Fin n),
      let D := L.foldr (fun ij t => rotationDerivative ij.1 ij.2 t)
      (∃ b : ℕ → ℝ, Summable b ∧ ∀ l u, ‖D (f l) u‖ ≤ b l) ∧
      ∀ u, HasSum (fun l => D (f l) u) (D g u)

end A056.Geometry.GHarmonicDecaySpec
