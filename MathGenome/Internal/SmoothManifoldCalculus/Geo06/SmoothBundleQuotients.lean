import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleQuotients
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.QuotientBundles

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.ConstantRankBundleMorphisms
namespace Geo06.SmoothBundleQuotients

open SmoothManifolds.QuotientBundles
open Specs.Geo06.ConstantRankBundleMorphisms (isSmoothSubbundle_iff_localBasisType)
open Specs.Geo06.SmoothBundleQuotients (exists_smoothQuotientType)

universe u v w z t

theorem exists_smoothQuotient_conditional
    (localBasis : isSmoothSubbundle_iff_localBasisType.{u,v,w}) :
    exists_smoothQuotientType.{u,v,w,z,t} := by
  intro n r a M _ S ι E _ _ _ B k K hK
  have hFrame := (localBasis B k K).mp hK
  obtain ⟨Q⟩ := exists_smoothQuotient.{u,v,w,z,t} B K k hFrame
  refine ⟨Q, fun p => ⟨quotientProjection_surjective K p, quotientProjection_kernel K p⟩, ?_⟩
  let _ := Q.topology
  intro s κ F _ _ _ D A hA
  obtain ⟨L, ⟨hSmooth, hComp⟩, hUnique⟩ :=
    smoothQuotient_factorization B D K k Q A.linearMap A.smooth hA
  refine ⟨⟨L, hSmooth⟩, hComp, ?_⟩
  intro G hG
  have heq := hUnique G.linearMap ⟨G.smooth, hG⟩
  cases G
  cases heq
  rfl

end Geo06.SmoothBundleQuotients

universe v8_closure_d7e9823af8d4ff8a_u0 v8_closure_d7e9823af8d4ff8a_u1 v8_closure_d7e9823af8d4ff8a_u2 v8_closure_d7e9823af8d4ff8a_u3 v8_closure_d7e9823af8d4ff8a_u4
theorem _root_.«Geo06».«SmoothBundleQuotients».«exists_smoothQuotient» : _root_.«Specs».«Geo06».«SmoothBundleQuotients».«exists_smoothQuotientType».{v8_closure_d7e9823af8d4ff8a_u0, v8_closure_d7e9823af8d4ff8a_u1, v8_closure_d7e9823af8d4ff8a_u2, v8_closure_d7e9823af8d4ff8a_u3, v8_closure_d7e9823af8d4ff8a_u4} :=
  @_root_.«Geo06».«SmoothBundleQuotients».«exists_smoothQuotient_conditional».{v8_closure_d7e9823af8d4ff8a_u0, v8_closure_d7e9823af8d4ff8a_u1, v8_closure_d7e9823af8d4ff8a_u2, v8_closure_d7e9823af8d4ff8a_u3, v8_closure_d7e9823af8d4ff8a_u4} (@_root_.«Geo06».«ConstantRankBundleMorphisms».«isSmoothSubbundle_iff_localBasis».{v8_closure_d7e9823af8d4ff8a_u0, v8_closure_d7e9823af8d4ff8a_u1, v8_closure_d7e9823af8d4ff8a_u2})
