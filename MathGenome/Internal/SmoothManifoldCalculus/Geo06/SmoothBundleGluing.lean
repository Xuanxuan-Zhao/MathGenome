import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleGluing
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleGluing

universe u v w z

namespace Geo06.BundleData

abbrev OverlapCocycle_conditional :
    Specs.Geo06.SmoothBundleGluing.OverlapCocycleType.{u,v} :=
  Specs.Geo06.SmoothBundleGluing.OverlapCocycleValue.{u,v}

abbrev SmoothVectorBundle_conditional :
    Specs.Geo06.SmoothBundleGluing.SmoothVectorBundleType.{u,v,w} :=
  Specs.Geo06.SmoothBundleGluing.SmoothVectorBundleValue.{u,v,w}

end Geo06.BundleData

namespace Geo06.SmoothBundleGluing

/-- The published gluing construction works on the overlap subtype and uses the
same local ambient-extension condition and ordinary product models. -/
theorem exists_gluedBundle_fromOverlap_conditional :
    Specs.Geo06.SmoothBundleGluing.exists_gluedBundle_fromOverlapType.{u,v} :=
  _root_.SmoothManifolds.exists_gluedBundle_fromOverlap.{u,v}

/-- The published coordinate-preserving isomorphism applies to arbitrary
realizations on the specified fiber types and has a smooth inverse. -/
theorem exists_unique_bundleIsomorphism_fromOverlap_conditional :
    Specs.Geo06.SmoothBundleGluing.exists_unique_bundleIsomorphism_fromOverlapType.{u,v,w,z} :=
  _root_.SmoothManifolds.exists_unique_bundleIsomorphism_fromOverlap.{u,v,w,z}

end Geo06.SmoothBundleGluing

universe v8_closure_42be8eefa41add6f_u0 v8_closure_42be8eefa41add6f_u1 v8_closure_42be8eefa41add6f_u2 v8_closure_42be8eefa41add6f_u3
abbrev _root_.«Geo06».«BundleData».«OverlapCocycle» : _root_.«Specs».«Geo06».«SmoothBundleGluing».«OverlapCocycleType».{v8_closure_42be8eefa41add6f_u0, v8_closure_42be8eefa41add6f_u1} :=
  @_root_.«Geo06».«BundleData».«OverlapCocycle_conditional».{v8_closure_42be8eefa41add6f_u0, v8_closure_42be8eefa41add6f_u1}
abbrev _root_.«Geo06».«BundleData».«SmoothVectorBundle» : _root_.«Specs».«Geo06».«SmoothBundleGluing».«SmoothVectorBundleType».{v8_closure_42be8eefa41add6f_u0, v8_closure_42be8eefa41add6f_u1, v8_closure_42be8eefa41add6f_u2} :=
  @_root_.«Geo06».«BundleData».«SmoothVectorBundle_conditional».{v8_closure_42be8eefa41add6f_u0, v8_closure_42be8eefa41add6f_u1, v8_closure_42be8eefa41add6f_u2}
theorem _root_.«Geo06».«SmoothBundleGluing».«exists_gluedBundle_fromOverlap» : _root_.«Specs».«Geo06».«SmoothBundleGluing».«exists_gluedBundle_fromOverlapType».{v8_closure_42be8eefa41add6f_u0, v8_closure_42be8eefa41add6f_u1} :=
  @_root_.«Geo06».«SmoothBundleGluing».«exists_gluedBundle_fromOverlap_conditional».{v8_closure_42be8eefa41add6f_u0, v8_closure_42be8eefa41add6f_u1}
theorem _root_.«Geo06».«SmoothBundleGluing».«exists_unique_bundleIsomorphism_fromOverlap» : _root_.«Specs».«Geo06».«SmoothBundleGluing».«exists_unique_bundleIsomorphism_fromOverlapType».{v8_closure_42be8eefa41add6f_u0, v8_closure_42be8eefa41add6f_u1, v8_closure_42be8eefa41add6f_u2, v8_closure_42be8eefa41add6f_u3} :=
  @_root_.«Geo06».«SmoothBundleGluing».«exists_unique_bundleIsomorphism_fromOverlap_conditional».{v8_closure_42be8eefa41add6f_u0, v8_closure_42be8eefa41add6f_u1, v8_closure_42be8eefa41add6f_u2, v8_closure_42be8eefa41add6f_u3}
