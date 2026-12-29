import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C05_MAP_HOMOTOPY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.TangentialPush

import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.IntegerPush
namespace A056.MapHomotopy

theorem push_conditional (integerPush : IntegerPushSpec.push) :
    MapHomotopySpec.push := by
  intro N q m T f K hT hf
  obtain ⟨F, hF, hmass⟩ := NormalPush.push hT hf
  refine ⟨F, hF, hmass, fun h => integerPush hT h hf hF.1, ?_⟩
  intro h
  exact integerPush (SmoothPush.bdNormal hT) h hf hF.2.2.2

theorem homotopy_conditional (integerHomotopy : IntegerPushSpec.homotopy) :
    MapHomotopySpec.homotopy := by
  intro N q m T f g K J F G hT hf hg hF hG
  obtain ⟨H, B, hH, hB, nH, nB, heq, hmass⟩ := NormalPush.homotopy hT hf hg hF hG
  exact ⟨H, B, hH, hB, nH, nB, heq, hmass,
    fun h => integerHomotopy hT h hf hg hH,
    fun h => integerHomotopy (SmoothPush.bdNormal hT) h hf hg hB⟩

theorem calculus_conditional : MapHomotopySpec.calculus :=
  ⟨NormalPush.unique, SmoothPush.interval, SmoothPush.interval_boundary,
    TangentialPush.product, SmoothHomotopy.homotopy⟩

end A056.MapHomotopy

theorem _root_.«A056».«MapHomotopy».«calculus» : _root_.«A056».«MapHomotopySpec».«calculus» :=
  @_root_.«A056».«MapHomotopy».«calculus_conditional»
theorem _root_.«A056».«MapHomotopy».«homotopy» : _root_.«A056».«MapHomotopySpec».«homotopy» :=
  @_root_.«A056».«MapHomotopy».«homotopy_conditional» (@_root_.«A056».«IntegerPush».«homotopy»)
theorem _root_.«A056».«MapHomotopy».«push» : _root_.«A056».«MapHomotopySpec».«push» :=
  @_root_.«A056».«MapHomotopy».«push_conditional» (@_root_.«A056».«IntegerPush».«push»)
