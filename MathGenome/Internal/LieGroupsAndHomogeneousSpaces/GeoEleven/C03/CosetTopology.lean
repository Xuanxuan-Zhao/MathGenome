import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Separation.Hausdorff

open Topology

namespace GeoEleven.C03

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The projection to left cosets is open, surjective, and quotient. -/
theorem isOpenQuotientMap_cosetMk (H : Subgroup G) :
    IsOpenQuotientMap (QuotientGroup.mk : G → G ⧸ H) :=
  IsOpenQuotientMap.of_isOpenMap_isQuotientMap
    QuotientGroup.isOpenMap_coe (QuotientGroup.isQuotientMap_mk H)

/-- Closedness of the subgroup makes equality of left cosets a closed relation. -/
theorem t2Space_coset [T2Space G] (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    T2Space (G ⧸ H) := by
  apply (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_cosetMk H)).2
  have hcontinuous : Continuous (fun p : G × G => p.1⁻¹ * p.2) :=
    continuous_fst.inv.mul continuous_snd
  have hrelation :
      {p : G × G | (QuotientGroup.mk p.1 : G ⧸ H) = QuotientGroup.mk p.2} =
        (fun p : G × G => p.1⁻¹ * p.2) ⁻¹' (H : Set G) := by
    ext p
    exact QuotientGroup.eq
  rw [hrelation]
  exact hH.preimage hcontinuous

/-- Images of a countable base under the open quotient projection give a countable base. -/
theorem secondCountableTopology_coset [SecondCountableTopology G] (H : Subgroup G) :
    SecondCountableTopology (G ⧸ H) :=
  (isOpenQuotientMap_cosetMk H).secondCountableTopology

end GeoEleven.C03
