import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLatticeCell

open Module Submodule
namespace A056.GLattice

/-- Every rational member occurs at its dimension. -/
def Adapted {n : ℕ} (B : E n ≃ₗ[ℝ] E n) (F : Set (Submodule ℝ (E n)))
    (b : Basis (Fin n) ℝ (E n)) : Prop :=
  span ℤ (Set.range b) = lattice B ∧
  ∀ V ∈ F, let s := b '' {i | i.val < finrank ℝ V}
           span ℝ s = V ∧ span ℤ s = lattice B ⊓ V.restrictScalars ℤ

namespace Spec

def rational_flag_basis : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n) (F : Set (Submodule ℝ (E n))),
    (∀ U ∈ F, ∀ V ∈ F, U ≤ V ∨ V ≤ U) →
    (∀ V ∈ F, span ℝ ((lattice B : Set (E n)) ∩ V) = V) →
    ∃ b, Adapted B F b

def rational_flag_basis_first : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n) (F : Set (Submodule ℝ (E n))),
    (∀ U ∈ F, ∀ V ∈ F, U ≤ V ∨ V ≤ U) →
    (∀ V ∈ F, span ℝ ((lattice B : Set (E n)) ∩ V) = V) →
    ∀ p : E n, p ≠ 0 → span ℤ {p} = lattice B ⊓ (span ℝ {p}).restrictScalars ℤ →
    (∀ V ∈ F, V ≠ ⊥ → p ∈ V) →
    ∃ b, Adapted B F b ∧ ∀ i : Fin n, i.val = 0 → b i = p

def lattice_flag_basis : Prop :=
  ∀ {n : ℕ} (B : E n ≃ₗ[ℝ] E n) (u : Fin n → E n),
    (∀ i, u i ∈ lattice B) → LinearIndependent ℝ u →
    ∃ b : Basis (Fin n) ℝ (E n), span ℤ (Set.range b) = lattice B ∧
      ∀ k : ℕ, let s := {i : Fin n | i.val < k}
               let V := span ℝ (u '' s)
               span ℝ (b '' s) = V ∧ span ℤ (b '' s) = lattice B ⊓ V.restrictScalars ℤ

end Spec
end A056.GLattice
