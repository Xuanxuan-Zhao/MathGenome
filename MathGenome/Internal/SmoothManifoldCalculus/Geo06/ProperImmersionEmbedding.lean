import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ProperImmersionEmbedding
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldMapClasses
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ManifoldTopology
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Proper and compact injective immersions of ordinary manifolds. -/

namespace Geo06.ProperImmersionEmbedding

open _root_.SmoothManifolds.ModelData
open Specs.Geo06.ProperImmersionEmbedding

universe u v

theorem proper_isClosedMap : proper_isClosedMapType.{u,v} := by
  intro n b M N _ _ T f hf hp
  let := T.hausdorff
  let := Geo06.ManifoldTopology.locallyCompactSpace T
  have hProper : IsProperMap f :=
    isProperMap_iff_isCompact_preimage.mpr ⟨hf, fun {K} hK => hp K hK⟩
  exact hProper.isClosedMap

theorem compact_isProper : compact_isProperType.{u,v} := by
  intro M N _ _ _ _ f hf K hK
  exact (hK.isClosed.preimage hf).isCompact

theorem proper_injective_immersion : proper_injective_immersionType.{u,v} := by
  intro m n a b M N _ _ _ _ _ _ A B r _ _ hB f hf hinj himm hp
  let T : TopologicalManifold n b N := ⟨inferInstance, inferInstance, B, hB.1⟩
  have hContinuous : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (hf x).1
  have hClosedEmbedding : Topology.IsClosedEmbedding f :=
    .of_continuous_injective_isClosedMap hContinuous hinj
      (proper_isClosedMap T f hContinuous hp)
  have hEmbedding : ManifoldMapClasses.IsEmbedding A B f :=
    ⟨himm, hinj, hClosedEmbedding.isEmbedding.toHomeomorph, fun _ => rfl⟩
  exact ⟨⟨hEmbedding, hf⟩, hClosedEmbedding.isClosed_range⟩

theorem compact_injective_immersion : compact_injective_immersionType.{u,v} := by
  intro m n a b M N _ _ _ _ _ _ _ A B r hr hA hB f hf hinj himm
  have hContinuous : Continuous f :=
    continuous_iff_continuousAt.mpr fun x => (hf x).1
  exact proper_injective_immersion hr hA hB f hf hinj himm (compact_isProper f hContinuous)

theorem proper_injective_smooth_immersion : proper_injective_smooth_immersionType.{u,v} := by
  intro m n a b M N _ _ S T f hf hinj himm hp
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let := T.topologicalManifold.hausdorff
  let := T.topologicalManifold.secondCountable
  exact proper_injective_immersion le_top S.smoothStructure.property.1
    T.smoothStructure.property.1 f hf hinj himm hp

theorem compact_injective_smooth_immersion : compact_injective_smooth_immersionType.{u,v} := by
  intro m n a b M N _ _ _ S T f hf hinj himm
  let := S.topologicalManifold.hausdorff
  let := S.topologicalManifold.secondCountable
  let := T.topologicalManifold.hausdorff
  let := T.topologicalManifold.secondCountable
  exact compact_injective_immersion le_top S.smoothStructure.property.1
    T.smoothStructure.property.1 f hf hinj himm

end Geo06.ProperImmersionEmbedding
