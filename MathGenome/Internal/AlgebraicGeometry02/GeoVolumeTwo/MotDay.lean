import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDay
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayConstruction
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotDayUniversal

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayConstruction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotDayUniversal
namespace GeoVolumeTwo.MotDay

/-- Apply the restriction theorem to the strong Yoneda map supplied by the
construction, keeping its chosen presheaf presentation and comparison. -/
theorem convolution_conditional.{u,v}
    (hConstruction : Mot.Day.Expected.construction.{u,v})
    (hUniversal : Mot.Day.Expected.universal.{u,v}) :
    Mot.Day.Expected.convolution.{u,v} := by
  intro X _ hSmall F e he
  obtain ⟨y, hRep, hFull, hDense, G, q, j, f, hq, hComponent, hYoneda, hColimits, hCompatible⟩ :=
    hConstruction X hSmall F e he
  refine ⟨y, hRep, hFull, hDense, G, q, j, f, hq, hComponent, hYoneda, hColimits, hCompatible, ?_⟩
  exact hUniversal X hSmall F e he y hRep hFull hDense G q j f hq hComponent hYoneda
    hColimits hCompatible

end GeoVolumeTwo.MotDay

universe v8_closure_7ca582fbe6f66dd3_u0 v8_closure_7ca582fbe6f66dd3_u1
theorem _root_.«GeoVolumeTwo».«MotDay».«convolution» : _root_.«GeoVolumeTwo».«Mot».«Day».«Expected».«convolution».{v8_closure_7ca582fbe6f66dd3_u0, v8_closure_7ca582fbe6f66dd3_u1} :=
  @_root_.«GeoVolumeTwo».«MotDay».«convolution_conditional».{v8_closure_7ca582fbe6f66dd3_u0, v8_closure_7ca582fbe6f66dd3_u1} (@_root_.«GeoVolumeTwo».«MotDayConstruction».«construction».{v8_closure_7ca582fbe6f66dd3_u0, v8_closure_7ca582fbe6f66dd3_u1}) (@_root_.«GeoVolumeTwo».«MotDay».«universal».{v8_closure_7ca582fbe6f66dd3_u0, v8_closure_7ca582fbe6f66dd3_u1})
