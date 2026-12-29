import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.GridData

open scoped ENNReal
namespace A056.FiniteGridNet.Spec

def finite : Prop :=
  ∀ {N : ℕ} {m : ℤ} {K : Set (E N)}, IsChainBox K → ∀ {δ b : ℝ}, 0 < δ → 0 ≤ b →
    {A : PolyhedralChain N m | IsCubical δ A ∧ currentSupport A.val ⊆ K ∧
      polyhedralMass A ≤ ENNReal.ofReal b}.Finite

def lower : Prop :=
  ∀ {N : ℕ} {m : ℤ} {δ : ℝ}, 0 < δ → ∀ A : PolyhedralChain N m,
    IsCubical δ A → A ≠ 0 → ENNReal.ofReal δ ^ m.toNat ≤ polyhedralMass A

end A056.FiniteGridNet.Spec
