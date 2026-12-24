import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClFlat
import Mathlib.Topology.Covering.Quotient

noncomputable section

open MeasureTheory Topology

namespace YeChenII

abbrev FullLattice := ClFlatSpec.FullLattice

abbrev FlatTorus := ClFlatSpec.FlatTorus

abbrev flatProjection := ClFlatSpec.flatProjection

abbrev IsFlatChart := ClFlatSpec.IsFlatChart

abbrev FlatSphereHolomorphicOn := ClFlatSpec.FlatSphereHolomorphicOn

abbrev FlatHolomorphicOn := ClFlatSpec.FlatHolomorphicOn

abbrev HasFlatSphereMultiplicity := ClFlatSpec.HasFlatSphereMultiplicity

abbrev HasFlatMultiplicity := ClFlatSpec.HasFlatMultiplicity

abbrev flatTorsion := ClFlatSpec.flatTorsion

abbrev FlatCoefficient := ClFlatSpec.FlatCoefficient

abbrev flatCoefficientIn := ClFlatSpec.flatCoefficientIn

abbrev flatBasisEquiv := ClFlatSpec.flatBasisEquiv

abbrev flatArea := ClFlatSpec.flatArea

theorem flatBasisEquiv_projection : ClFlatSpec.flatBasisEquiv_projection_type := by
  intro Λ b hb z i
  rfl

instance flatTorusBorelSpace (Λ : FullLattice) : BorelSpace (FlatTorus Λ) := by
  let : DiscreteTopology Λ.carrier.toAddSubgroup := Λ.discrete
  exact QuotientAddGroup.borelSpace

theorem flatArea_univ : ClFlatSpec.flatArea_univ_type := by
  intro Λ b hb
  let e := flatBasisEquiv Λ b hb
  have hmeas : Measurable e.symm := e.symm.continuous.measurable
  change Measure.map e.symm (Measure.addHaarMeasure ⊤) Set.univ = 1
  rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
  exact Measure.addHaarMeasure_self (K₀ := ⊤)

theorem exists_flatChart : ClFlatSpec.exists_flatChart_type := by
  intro Λ z
  have hd : IsDiscrete (Λ.carrier.toAddSubgroup : Set ℂ) := ⟨Λ.discrete⟩
  have hl : IsLocalHomeomorph (flatProjection Λ) :=
    (Λ.carrier.toAddSubgroup.isAddQuotientCoveringMap_of_comm hd).isLocalHomeomorph
  obtain ⟨e, hz, he⟩ := hl z
  exact ⟨e.symm, fun w _ => congrFun he.symm w, hz⟩

end YeChenII
