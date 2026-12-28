import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch22.TorusSurface

/-! AN04, §7.1. Use the D12 quotient and projection throughout, including
for a negatively oriented pair. -/
namespace Specs.FourVolumeAnalysis.AN04.PositivePeriods
open D12Complex.TorusSurface

def nondegenerate : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] → a ≠ 0 ∧ (b / a).im ≠ 0

def orient : Prop :=
  ∀ a b : ℂ, LinearIndependent ℝ ![a, b] →
    ∃ c : ℂ, (c = b ∨ c = -b) ∧ a ≠ 0 ∧ 0 < (c / a).im ∧
      lattice a c = lattice a b

def periodic_iff : Prop :=
  ∀ a b c : ℂ, lattice a c = lattice a b →
    ∀ {A : Type*} (f : ℂ → A), Periodic a c f ↔ Periodic a b f

/-- Includes transport of any assertion about the actual quotient map,
e.g. completeness and injectivity on a set of representatives. -/
def quotient_iff : Prop :=
  ∀ a b c : ℂ, lattice a c = lattice a b →
    ∀ P : (L : Submodule ℤ ℂ) → (ℂ →+ ℂ ⧸ L.toAddSubgroup) → Prop,
      P (lattice a c) (projection a c) ↔ P (lattice a b) (projection a b)

def class_equiv : Prop :=
  ∀ a b c : ℂ, lattice a c = lattice a b →
    ∃ e : Torus a c ≃+ Torus a b,
      (∀ z, e (projection a c z) = projection a b z) ∧
      (∀ S : Set ℂ, e '' (projection a c '' S) = projection a b '' S) ∧
      ∀ (s : Finset (Torus a c)) (g : Torus a b → ℂ),
        ∑ x ∈ s.map e.toEquiv.toEmbedding, g x = ∑ x ∈ s, g (e x)

def lattice_sums : Prop :=
  ∀ a b c : ℂ, lattice a c = lattice a b →
    ∀ {A : Type*} [AddCommMonoid A] [TopologicalSpace A] (f : ℂ → A),
      (∑' l : lattice a c, f l) = (∑' l : lattice a b, f l) ∧
      (∑' l : {l : lattice a c // l ≠ 0}, f l.1) =
        (∑' l : {l : lattice a b // l ≠ 0}, f l.1)

end Specs.FourVolumeAnalysis.AN04.PositivePeriods
