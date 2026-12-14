import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom

namespace LocalUniformity.PolynomialCRTSpec

universe u v

def gcdGridStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} (F : FilteredLieGroup N k)
    (Γ : Subgroup N.G) (m n : ℕ) (g : ℝ → N.G),
    0 < m → 0 < n →
    (F.OnGrid (m.gcd n : ℝ) Γ g ↔ F.OnGrid (m : ℝ) Γ g ∧ F.OnGrid (n : ℝ) Γ g)

def reciprocalIntersectionStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} (F : FilteredLieGroup N k)
    (Γ : Subgroup N.G) (a b : ℕ) (g : ℝ → N.G),
    0 < a → 0 < b → a.Coprime b →
    (F.OnGrid ((↑(a * b) : ℝ)⁻¹) Γ g ↔
      F.OnGrid ((a : ℝ)⁻¹) Γ g ∧ F.OnGrid ((b : ℝ)⁻¹) Γ g)

def reciprocalProductStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} (F : FilteredLieGroup N k)
    (Γ : Subgroup N.G) (a b : ℕ) (g : ℝ → N.G),
    0 < a → 0 < b → a.Coprime b →
    (F.OnGrid 1 Γ g ↔ ∃ A B : ℝ → N.G,
      F.OnGrid ((a : ℝ)⁻¹) Γ A ∧ F.OnGrid ((b : ℝ)⁻¹) Γ B ∧ g = A * B)

def leastSamplingIntegerStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} (F : FilteredLieGroup N k)
    (Γ : Subgroup N.G) (g : ℝ → N.G),
    (∃ n : ℕ, 0 < n ∧ F.OnGrid (n : ℝ) Γ g) →
    ∃ d : ℕ, 0 < d ∧ F.OnGrid (d : ℝ) Γ g ∧
      (∀ n : ℕ, 0 < n → F.OnGrid (n : ℝ) Γ g → d ≤ n) ∧
      ∀ n : ℕ, 0 < n → (F.OnGrid (n : ℝ) Γ g ↔ d ∣ n)

def simultaneousStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k s : ℕ} (F : FilteredLieGroup N k)
    (Γ : Subgroup N.G) (a : Fin s → ℕ) (g : Fin s → ℝ → N.G),
    (∀ j, 0 < a j) → Pairwise (fun i j => (a i).Coprime (a j)) →
    (∀ j, F.OnGrid 1 Γ (g j)) →
    ∃ γ : ℝ → N.G, F.OnGrid 1 Γ γ ∧
      ∀ j, F.OnGrid ((a j : ℝ)⁻¹) Γ ((g j)⁻¹ * γ)

def commonCoreStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k s : ℕ} (F : FilteredLieGroup N k)
    (Γ : Subgroup N.G) (a : Fin s → ℕ)
    (h : ℝ → N.G) (hj ε g : Fin s → ℝ → N.G),
    (∀ j, 0 < a j) → Pairwise (fun i j => (a i).Coprime (a j)) →
    F.IsAdapted h → (∀ j, F.OnGrid 1 Γ (g j)) →
    (∀ j, hj j = ε j * h * g j) →
    ∃ γ : ℝ → N.G, F.OnGrid 1 Γ γ ∧ F.IsAdapted (h * γ) ∧
      (∀ n : ℤ, (QuotientGroup.mk ((h * γ) (n : ℝ)) : N.G ⧸ Γ) =
        QuotientGroup.mk (h (n : ℝ))) ∧
      ∀ j, F.OnGrid ((a j : ℝ)⁻¹) Γ (γ⁻¹ * g j) ∧
        hj j = ε j * (h * γ) * (γ⁻¹ * g j)

end LocalUniformity.PolynomialCRTSpec
