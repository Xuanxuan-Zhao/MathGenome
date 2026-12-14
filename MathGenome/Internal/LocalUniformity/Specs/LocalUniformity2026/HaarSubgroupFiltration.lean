import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.HaarSubgroupGeometry

namespace LocalUniformity.HaarSubgroupFiltrationSpec

universe u v

/-- The induced layers and the intersection lattice in the actual subgroup topology. -/
def inducedFiltrationStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} (M : FilteredNilmanifold N k)
    (H : Subgroup N.G), IsRationalSubgroup M.lattice H →
    let L := fun i => (M.layer i).subgroupOf H
    let Δ := M.lattice.subgroupOf H
    L 0 = ⊤ ∧ L 1 = ⊤ ∧ Antitone L ∧ (∀ i, k < i → L i = ⊥) ∧
      (∀ i j, ⁅L i, L j⁆ ≤ L (i + j)) ∧
      (∀ i, IsClosed (L i : Set H)) ∧ (∀ i, IsConnected (L i : Set H)) ∧
      (∀ i, IsLattice (Δ.subgroupOf (L i)))

/-- An intrinsic realization with the original degree, layers, lattice and exponential. -/
def intrinsicFiltrationStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k : ℕ} (M : FilteredNilmanifold N k)
    (H : Subgroup N.G), IsRationalSubgroup M.lattice H →
    ∃ (S : LieSubalgebra ℝ N.Algebra) (N_H : NilpotentLieGroup.{u,v})
      (f : N_H.G ≃* H) (A : N_H.Algebra ≃ₗ[ℝ] S) (M_H : FilteredNilmanifold N_H k),
      (S : Set N.Algebra) = N.exp ⁻¹' (H : Set N.G) ∧
      Continuous f ∧ Continuous f.symm ∧
      (∀ X : N_H.Algebra, ((f (N_H.exp X) : H) : N.G) =
        N.exp ((A X : S) : N.Algebra)) ∧
      M_H.lattice = (M.lattice.subgroupOf H).comap f.toMonoidHom ∧
      ∀ i, M_H.layer i = ((M.layer i).subgroupOf H).comap f.toMonoidHom

end LocalUniformity.HaarSubgroupFiltrationSpec
