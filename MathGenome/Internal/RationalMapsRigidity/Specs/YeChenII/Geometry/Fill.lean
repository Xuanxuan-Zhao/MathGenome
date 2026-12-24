import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Planar

open Set

noncomputable section

namespace YeChenII.FillSpec

open DiskSpec

/-- The diameter test for the complementary component left out of the fill. -/
def LargeComplementaryComponent (E C : Set S) : Prop :=
  (∃ x ∈ Eᶜ, C = connectedComponentIn Eᶜ x) ∧ Real.pi / 3 ≤ sphericalDiam C

abbrev fill_type := Set S → Set S

/-- The complement of the large complementary component. The geometric
definition applies on the hypotheses of `fill_omitted_component_type`. -/
def fill : fill_type := fun E =>
  (Classical.epsilon (LargeComplementaryComponent E))ᶜ

def fill_omitted_component_type : Prop :=
  ∀ E : Set S, IsCompact E → IsConnected E → sphericalDiam E < Real.pi / 10 →
    (∃! C, LargeComplementaryComponent E C) ∧ LargeComplementaryComponent E (fill E)ᶜ

def fill_properties_type : Prop :=
  ∀ E : Set S, IsCompact E → IsConnected E → sphericalDiam E < Real.pi / 10 →
    E ⊆ fill E ∧ IsCompact (fill E) ∧ IsConnected (fill E) ∧
      frontier (fill E) ⊆ E ∧ sphericalDiam (fill E) ≤ 2 * sphericalDiam E

/-- The containment applies to Jordan disks via connectedness of their complement.
Only that property of the containing region is needed. -/
def fill_subset_type : Prop :=
  ∀ E U : Set S, IsCompact E → IsConnected E → sphericalDiam E < Real.pi / 10 →
    E ⊆ U → IsConnected Uᶜ → Real.pi / 3 ≤ sphericalDiam Uᶜ → fill E ⊆ U

/-- In particular, a Jordan disk contains the fill when its complement has the
required diameter. The disk is used through its open-disk parametrization. -/
def fill_subset_jordan_disk_type : Prop :=
  ∀ E U : Set S, IsCompact E → IsConnected E → sphericalDiam E < Real.pi / 10 →
    E ⊆ U → IsOpen U → Nonempty (U ≃ₜ ↥unitDisk) →
    Real.pi / 3 ≤ sphericalDiam Uᶜ → fill E ⊆ U

def fill_interior_components_type : Prop :=
  ∀ E : Set S, IsCompact E → IsConnected E → sphericalDiam E < Real.pi / 10 →
    ∀ x ∈ interior (fill E), IsSimplyConnected (connectedComponentIn (interior (fill E)) x)

end YeChenII.FillSpec
