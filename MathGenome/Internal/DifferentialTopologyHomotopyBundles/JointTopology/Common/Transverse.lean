import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Transverse
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTransversality
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates

namespace JointTopology.Transverse
open SmoothManifolds TransverseContracts
universe u

theorem preimage : preimageType.{u} := by
  intro m n k a b c M N _ _ A T s R f hT hR he hf ht hbt
  obtain ⟨B, hB, _⟩ := DCoordinates.boundary.{u,u} A
  have h := (DTransversality.p104 A T R f hf he).mp ht
  have hb := (DTransversality.boundaryP104 A T R f hf he).mp hbt B hB
  obtain ⟨hle, hempty, hface⟩ := TransversePreimage.transverse_preimage_dimension
    A T s R f B hT hR he hf hB h hb
  obtain ⟨P, hP, hbd, hdim⟩ := TransversePreimage.transverse_preimage_structure
    A T s R f B hT hR he hf hB h hb
  refine ⟨hempty, hface, P, hP, hbd, ?_, ?_⟩
  · intro hne
    obtain ⟨x, hx⟩ := hne
    exact ⟨(DTransversality.definingSubmersion T R Subtype.val hT hR he ⟨f x,hx⟩).1,
      hle ⟨x,hx⟩, hdim ⟨x,hx⟩⟩
  · intro p
    obtain ⟨L, hL, _⟩ := differential_exists A T f hf p.val
    obtain ⟨I, hI, _⟩ := differential_exists R T Subtype.val he.1 ⟨f p.val,p.property⟩
    obtain ⟨K, hK, _⟩ := differential_exists P A Subtype.val hP.1 p
    exact ⟨L, I, K, hL, hI, hK, TransversePreimage.transverse_preimage_tangent
      A T s R f hT hR he hf h P hP p L I K hL hI hK⟩

theorem regularLevel : regularLevelType.{u} := by
  intro m n a b M N _ _ A T f hA hT hf y hy
  have dim := RegularLevels.regular_fiber_dimension A T f hA hT hf y hy
  obtain ⟨P, hP, hbd, hdim, _⟩ :=
    RegularLevels.regular_fiber_structure A T f hA hT hf y hy
  refine ⟨dim.2, P, hP, hbd, hdim, ?_⟩
  intro p
  obtain ⟨L, hL, _⟩ := differential_exists A T f hf p.val
  obtain ⟨K, hK, _⟩ := differential_exists P A Subtype.val hP.1 p
  exact ⟨L, K, hL, hK, RegularLevels.regular_fiber_tangent
    A T f hA hT hf y hy P hP p L K hL hK⟩

end JointTopology.Transverse
