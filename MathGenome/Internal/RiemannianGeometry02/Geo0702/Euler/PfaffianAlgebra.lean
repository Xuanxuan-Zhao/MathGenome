import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.PfaffianLocalAlgebra
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.EulerPullbackNaturality

import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerGlobalAssembly
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Euler.EulerPullbackNaturality
/-! Conditional assembly of the Pfaffian algebra and Euler form results. -/

set_option autoImplicit false

namespace Geo0702.Euler.PfaffianAlgebra

open Specs.Geo0702.Euler.PfaffianAlgebra

noncomputable def covariantD_conditional.{u} : covariantDType.{u} :=
  @PfaffianLocalAlgebra.covariantD.{u}

theorem invariance_conditional.{u} : invarianceType.{u} :=
  PfaffianLocalAlgebra.invariance.{u}

theorem covariantLeibniz_conditional.{u} : covariantLeibnizType.{u} :=
  PfaffianLocalAlgebra.covariantLeibniz.{u}

theorem bianchi_conditional.{u} : bianchiType.{u} :=
  PfaffianLocalAlgebra.bianchi.{u}

theorem localClosed_conditional.{u} : localClosedType.{u} :=
  PfaffianLocalAlgebra.localClosed.{u}

theorem globalEuler_conditional.{u, v} (h : globalEulerType.{u, v}) : globalEulerType.{u, v} :=
  h

theorem naturalEuler_conditional.{u, v}
    (h : Specs.Geo0702.Euler.EulerPullbackNaturality.naturalEulerType.{u, v}) :
    naturalEulerType.{u, v} :=
  h

theorem polarizedPullback_conditional.{u} : polarizedPullbackType.{u} :=
  PfaffianLocalAlgebra.polarizedPullback.{u}

end Geo0702.Euler.PfaffianAlgebra

universe v8_closure_7ab9e884c2ee7de8_u0 v8_closure_7ab9e884c2ee7de8_u1
theorem _root_.«Geo0702».«Euler».«PfaffianAlgebra».«bianchi» : _root_.«Specs».«Geo0702».«Euler».«PfaffianAlgebra».«bianchiType».{v8_closure_7ab9e884c2ee7de8_u0} :=
  @_root_.«Geo0702».«Euler».«PfaffianAlgebra».«bianchi_conditional».{v8_closure_7ab9e884c2ee7de8_u0}
noncomputable def _root_.«Geo0702».«Euler».«PfaffianAlgebra».«covariantD» : _root_.«Specs».«Geo0702».«Euler».«PfaffianAlgebra».«covariantDType».{v8_closure_7ab9e884c2ee7de8_u0} :=
  @_root_.«Geo0702».«Euler».«PfaffianAlgebra».«covariantD_conditional».{v8_closure_7ab9e884c2ee7de8_u0}
theorem _root_.«Geo0702».«Euler».«PfaffianAlgebra».«covariantLeibniz» : _root_.«Specs».«Geo0702».«Euler».«PfaffianAlgebra».«covariantLeibnizType».{v8_closure_7ab9e884c2ee7de8_u0} :=
  @_root_.«Geo0702».«Euler».«PfaffianAlgebra».«covariantLeibniz_conditional».{v8_closure_7ab9e884c2ee7de8_u0}
theorem _root_.«Geo0702».«Euler».«PfaffianAlgebra».«globalEuler» : _root_.«Specs».«Geo0702».«Euler».«PfaffianAlgebra».«globalEulerType».{v8_closure_7ab9e884c2ee7de8_u0, v8_closure_7ab9e884c2ee7de8_u1} :=
  @_root_.«Geo0702».«Euler».«PfaffianAlgebra».«globalEuler_conditional».{v8_closure_7ab9e884c2ee7de8_u0, v8_closure_7ab9e884c2ee7de8_u1} (@_root_.«Geo0702».«Euler».«EulerGlobalAssembly».«globalEuler».{v8_closure_7ab9e884c2ee7de8_u0, v8_closure_7ab9e884c2ee7de8_u1})
theorem _root_.«Geo0702».«Euler».«PfaffianAlgebra».«invariance» : _root_.«Specs».«Geo0702».«Euler».«PfaffianAlgebra».«invarianceType».{v8_closure_7ab9e884c2ee7de8_u0} :=
  @_root_.«Geo0702».«Euler».«PfaffianAlgebra».«invariance_conditional».{v8_closure_7ab9e884c2ee7de8_u0}
theorem _root_.«Geo0702».«Euler».«PfaffianAlgebra».«localClosed» : _root_.«Specs».«Geo0702».«Euler».«PfaffianAlgebra».«localClosedType».{v8_closure_7ab9e884c2ee7de8_u0} :=
  @_root_.«Geo0702».«Euler».«PfaffianAlgebra».«localClosed_conditional».{v8_closure_7ab9e884c2ee7de8_u0}
theorem _root_.«Geo0702».«Euler».«PfaffianAlgebra».«naturalEuler» : _root_.«Specs».«Geo0702».«Euler».«PfaffianAlgebra».«naturalEulerType».{v8_closure_7ab9e884c2ee7de8_u0, v8_closure_7ab9e884c2ee7de8_u1} :=
  @_root_.«Geo0702».«Euler».«PfaffianAlgebra».«naturalEuler_conditional».{v8_closure_7ab9e884c2ee7de8_u0, v8_closure_7ab9e884c2ee7de8_u1} (@_root_.«Geo0702».«Euler».«EulerPullbackNaturality».«naturalEuler».{v8_closure_7ab9e884c2ee7de8_u0, v8_closure_7ab9e884c2ee7de8_u1})
theorem _root_.«Geo0702».«Euler».«PfaffianAlgebra».«polarizedPullback» : _root_.«Specs».«Geo0702».«Euler».«PfaffianAlgebra».«polarizedPullbackType».{v8_closure_7ab9e884c2ee7de8_u0} :=
  @_root_.«Geo0702».«Euler».«PfaffianAlgebra».«polarizedPullback_conditional».{v8_closure_7ab9e884c2ee7de8_u0}
