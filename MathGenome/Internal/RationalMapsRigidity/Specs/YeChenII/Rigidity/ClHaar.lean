import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClTorsion
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Covering.Quotient

noncomputable section

open MeasureTheory TopologicalSpace

namespace YeChenII.ClHaarSpec

open ClFlatSpec

/-- Lattice-coordinate area is the Haar measure normalized on the whole torus. -/
abbrev flatArea_eq_haar_type : Prop :=
  ∀ (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier),
    letI : DiscreteTopology Λ.carrier.toAddSubgroup := Λ.discrete
    letI : BorelSpace (FlatTorus Λ) := QuotientAddGroup.borelSpace
    ∃ K : PositiveCompacts (FlatTorus Λ), (K : Set (FlatTorus Λ)) = Set.univ ∧
      flatArea Λ b hb = Measure.addHaarMeasure K

/-- The probability measure obtained from lattice coordinates is basis independent. -/
abbrev flatArea_basis_independent_type : Prop :=
  ∀ (Λ : FullLattice) (b c : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier)
    (hc : Submodule.span ℤ (Set.range c) = Λ.carrier),
    flatArea Λ b hb = flatArea Λ c hc

/-- A translation chart identifies Haar null sets with plane-area null sets. -/
abbrev flatArea_chart_null_iff_type : Prop :=
  ∀ (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier)
    (e : OpenPartialHomeomorph (FlatTorus Λ) ℂ), IsFlatChart Λ e →
    ∀ U : Set (FlatTorus Λ), MeasurableSet U → U ⊆ e.source →
      (flatArea Λ b hb U = 0 ↔ (volume : Measure ℂ) (e '' U) = 0)

/-- Integer multiplication followed by any translation preserves normalized area. -/
abbrev flatAffine_measurePreserving_type : Prop :=
  ∀ (Λ : FullLattice) (b : Module.Basis (Fin 2) ℝ ℂ)
    (hb : Submodule.span ℤ (Set.range b) = Λ.carrier)
    (m : ℕ), 2 ≤ m → ∀ β : FlatTorus Λ,
    MeasurePreserving (ClTorsionSpec.flatAffine Λ m β) (flatArea Λ b hb) (flatArea Λ b hb)

end YeChenII.ClHaarSpec
