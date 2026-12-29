import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHarmonics

noncomputable section
namespace A056.Geometry.GHarmonicBasisSpec

def polynomial_mem : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ P : MvPolynomial (Fin n) ℝ,
    restrictPolynomial n P ∈ ⨆ l, sphericalHarmonics n l

def uniform_density : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ f : UnitSphere n → ℝ, Continuous f →
    ∀ ε : ℝ, 0 < ε → ∃ Y ∈ ⨆ l, sphericalHarmonics n l,
      ∀ u, |f u - Y u| < ε

def dimension : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ l : ℕ, FiniteDimensional ℝ (sphericalHarmonics n l) ∧
    Module.finrank ℝ (sphericalHarmonics n l) ≤ (l + n - 1).choose (n - 1)

def parity : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {l : ℕ} {Y : UnitSphere n → ℝ}, Y ∈ sphericalHarmonics n l →
    ∀ u, Y (-u) = (-1 : ℝ)^l * Y u

def orthogonal : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {l : ℕ} {Y : UnitSphere n → ℝ}, Y ∈ sphericalHarmonics n l →
    ∀ g : O n, (fun u => Y (rotateSphere u g)) ∈ sphericalHarmonics n l

def infinitesimal : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {l : ℕ} {Y : UnitSphere n → ℝ}, Y ∈ sphericalHarmonics n l →
    ∀ i j : Fin n, rotationDerivative i j Y ∈ sphericalHarmonics n l

end A056.Geometry.GHarmonicBasisSpec
