import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.Haar
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup
import Mathlib.Topology.ContinuousMap.Algebra

open AN06.Groups AN06.Groups.Haar MeasureTheory

namespace Specs.GeoEleven.D03.InducedModel

universe u v

variable {L : Type u} [Group L] [TopologicalSpace L]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

section SquareIntegrable

variable [IsTopologicalGroup L] [T2Space L] [CompactSpace L]
  [MeasurableSpace L] [BorelSpace L]

/-- The equivariant subspace in Bochner L² of normalized Haar measure. The
exceptional null set can depend on the subgroup element. -/
noncomputable def inducedSubspace (J : Subgroup L) (τ : UnitaryRepresentation J E) :
    Submodule ℂ (Lp E 2 (compactHaar L)) where
  carrier := {a | ∀ j : J, ∀ᵐ x ∂(compactHaar L), τ j (a (x * (j : L))) = a x}
  zero_mem' := by
    intro j
    have h := Lp.coeFn_zero E 2 (compactHaar L)
    have hj := (compactHaar_measurePreserving_mul_right L (j : L)).quasiMeasurePreserving
    filter_upwards [h, hj.ae_eq_comp h] with x hx hxj
    change (0 : Lp E 2 (compactHaar L)) x = 0 at hx
    change (0 : Lp E 2 (compactHaar L)) (x * (j : L)) = 0 at hxj
    rw [hxj, hx, map_zero]
  add_mem' := by
    intro a b ha hb j
    have h := Lp.coeFn_add a b
    have hj := (compactHaar_measurePreserving_mul_right L (j : L)).quasiMeasurePreserving
    filter_upwards [ha j, hb j, h, hj.ae_eq_comp h] with x hax hbx hx hxj
    change (a + b) x = a x + b x at hx
    change (a + b) (x * (j : L)) = a (x * (j : L)) + b (x * (j : L)) at hxj
    rw [hxj, hx, map_add, hax, hbx]
  smul_mem' := by
    intro c a ha j
    have h := Lp.coeFn_smul c a
    have hj := (compactHaar_measurePreserving_mul_right L (j : L)).quasiMeasurePreserving
    filter_upwards [ha j, h, hj.ae_eq_comp h] with x hax hx hxj
    change (c • a) x = c • a x at hx
    change (c • a) (x * (j : L)) = c • a (x * (j : L)) at hxj
    rw [hxj, hx, map_smul, hax]

end SquareIntegrable

/-- Continuous equivariant functions, with covariance at every point. -/
def continuousInducedSubspace (J : Subgroup L) (τ : UnitaryRepresentation J E) :
    Submodule ℂ C(L, E) where
  carrier := {a | ∀ (j : J) (x : L), a (x * (j : L)) = τ j⁻¹ (a x)}
  zero_mem' := fun j _ => (map_zero (τ j⁻¹)).symm
  add_mem' := by
    intro a b ha hb j x
    change a (x * (j : L)) + b (x * (j : L)) = τ j⁻¹ (a x + b x)
    rw [ha j x, hb j x, map_add]
  smul_mem' := by
    intro c a ha j x
    change c • a (x * (j : L)) = τ j⁻¹ (c • a x)
    rw [ha j x, map_smul]

/-- Transport the subgroup action to the preimage of H in K under K → L. -/
def transportToSubgroupOf {H K : Subgroup L} (hHK : H ≤ K)
    (τ : UnitaryRepresentation H E) : UnitaryRepresentation (H.subgroupOf K) E :=
  ComplexActions.restrictUnitary τ (Subgroup.subgroupOfContinuousMulEquivOfLe hHK :
    H.subgroupOf K →ₜ* H)

def isClosedSubgroupOfProp : Prop :=
  ∀ {L : Type u} [Group L] [TopologicalSpace L] {H K : Subgroup L},
    IsClosed (H : Set L) → IsClosed (H.subgroupOf K : Set K)

def measurePreservingSubgroupOfProp : Prop :=
  ∀ {L : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
    {H K : Subgroup L} [CompactSpace H] [CompactSpace (H.subgroupOf K)]
    [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (H.subgroupOf K)]
    [BorelSpace (H.subgroupOf K)] (hHK : H ≤ K),
    MeasurePreserving (Subgroup.subgroupOfContinuousMulEquivOfLe hHK)
      (compactHaar (H.subgroupOf K)) (compactHaar H)

set_option linter.checkUnivs false in
section

def inducedSubspaceType := type_of% (@inducedSubspace)
def continuousInducedSubspaceType := type_of% (@continuousInducedSubspace)
def transportToSubgroupOfType := type_of% (@transportToSubgroupOf)

end

end Specs.GeoEleven.D03.InducedModel
