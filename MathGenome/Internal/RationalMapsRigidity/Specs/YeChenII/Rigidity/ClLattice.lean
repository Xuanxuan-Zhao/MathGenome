import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClFlat
import Mathlib.Topology.Covering.Basic

open Filter Topology
open scoped Topology

namespace YeChenII.ClLatticeSpec

open ClFlatSpec

abbrev exists_flatLatticeBasis_type : Prop :=
  ∀ Λ : FullLattice, ∃ b : Module.Basis (Fin 2) ℝ ℂ,
    Submodule.span ℤ (Set.range b) = Λ.carrier

/-- The half-open parallelogram given by real basis coordinates in `[0, 1)` is bounded. -/
abbrev flatFundamentalDomain_bounded_type : Prop :=
  ∀ b : Module.Basis (Fin 2) ℝ ℂ, Bornology.IsBounded (ZSpan.fundamentalDomain b)

/-- Every coset has exactly one representative in the half-open parallelogram. -/
abbrev flatFundamentalDomain_unique_type : Prop :=
  ∀ (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ),
    Submodule.span ℤ (Set.range b) = Λ.carrier →
    ∀ u : FlatTorus Λ, ∃! z : ℂ, z ∈ ZSpan.fundamentalDomain b ∧ flatProjection Λ z = u

abbrev flatTorus_compact_type : Prop :=
  ∀ Λ : FullLattice, IsCompact (Set.univ : Set (FlatTorus Λ))

abbrev flatTorus_connected_type : Prop :=
  ∀ Λ : FullLattice, IsConnected (Set.univ : Set (FlatTorus Λ))

abbrev flatProjection_covering_type : Prop :=
  ∀ Λ : FullLattice, IsCoveringMap (flatProjection Λ)

/-- In the indicated target chart the local projection is the identity on an open set,
so both it and its local inverse are holomorphic in these coordinates. -/
abbrev flatProjection_localCoordinates_type : Prop :=
  ∀ (Λ : FullLattice) (z : ℂ),
    ∃ e : OpenPartialHomeomorph (FlatTorus Λ) ℂ,
      IsFlatChart Λ e ∧ z ∈ e.target ∧
      Set.EqOn (e ∘ flatProjection Λ) id e.target

/-- A change of translation coordinates is locally addition by a lattice vector. -/
abbrev flatChart_transition_type : Prop :=
  ∀ (Λ : FullLattice) (e e' : OpenPartialHomeomorph (FlatTorus Λ) ℂ),
    IsFlatChart Λ e → IsFlatChart Λ e' →
    ∀ z ∈ e.target, e.symm z ∈ e'.source →
      ∃ a : Λ.carrier, (fun w => e' (e.symm w)) =ᶠ[𝓝 z] (fun w => w + (a : ℂ))

abbrev exists_flatCoordinateEquiv_type : Prop :=
  ∀ Λ : FullLattice,
    ∃ (b : Module.Basis (Fin 2) ℝ ℂ) (e : FlatTorus Λ ≃ₜ+ UnitAddTorus (Fin 2)),
      Submodule.span ℤ (Set.range b) = Λ.carrier ∧
      ∀ (z : ℂ) (i : Fin 2), e (flatProjection Λ z) i = (b.equivFun z i : UnitAddCircle)

end YeChenII.ClLatticeSpec
