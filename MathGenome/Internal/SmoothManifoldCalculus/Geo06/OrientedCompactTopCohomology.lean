import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedCompactTopCohomology
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompactFormComplex
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.OrientedTopDegree

/-! Integration on the full compact-support quotient in top degree. -/

set_option autoImplicit false

namespace Geo06.OrientedCompactTopCohomology

open Specs.Geo06.OrientedCompactTopCohomology
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.CompactSupportData
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

theorem top_degree_conditional : top_degreeType.{u} := by
  intro n a M _ _ S hb o C B K D
  obtain ⟨e, he⟩ := SmoothManifolds.OrientedTopDegreeResults.top_degree
    S hb o C B K.val D (Specs.Geo06.OrientedIntegration.integralValue o)
    (Geo06.OrientedIntegration.integral_spec o)
  refine ⟨e, fun ω => ?_⟩
  have hω := SmoothManifolds.OrientedTopDegreeResults.top_closed D ω
  exact ⟨hω, he ⟨ω, hω⟩⟩

private theorem exact_iff_compact_primitive
    {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
    {K : CanonicalCalculus C B} (D : CompactCalculus K.val ⊤)
    (k : ℕ) (ω : D.complex.closed k) :
    ω.val ∈ D.complex.exact k ↔ HasCompactPrimitive K k (D.inclusion.map k ω.val) := by
  cases k with
  | zero =>
    change ω.val = 0 ↔ D.inclusion.map 0 ω.val = 0
    rw [← (D.inclusion.map 0).map_zero]
    exact (D.injective 0).eq_iff.symm
  | succ k =>
    exact (D.complex.class_zero_iff (k + 1) ω).symm.trans
      (Geo06.CompactFormComplex.class_zero_iff_compact_primitive D k ω)

theorem exact_iff_integral_zero_conditional : exact_iff_integral_zeroType.{u} := by
  intro n a M _ _ S hb o C B K D ω
  obtain ⟨η, hη, hexact⟩ := SmoothManifolds.OrientedTopDegreeResults.exact_iff_integral_zero
    S hb o C B K.val D (Specs.Geo06.OrientedIntegration.integralValue o)
    (Geo06.OrientedIntegration.integral_spec o) ω
  have hω := SmoothManifolds.OrientedTopDegreeResults.top_closed D ω
  exact ⟨η, hη, hexact.symm, hexact.symm.trans (exact_iff_compact_primitive D n ⟨ω, hω⟩)⟩

theorem zero_dimension_conditional : zero_dimensionType.{u} := by
  intro a M _ _ S o C B K D
  obtain ⟨hM, he⟩ := SmoothManifolds.OrientedTopDegreeResults.zero_dimension
    S o C B K.val D (Specs.Geo06.OrientedIntegration.integralValue o)
    (Geo06.OrientedIntegration.integral_spec o)
  refine ⟨hM, fun ω p => ?_⟩
  obtain ⟨η, hη, hintegral, _⟩ := he ω p
  exact ⟨η, hη, hintegral⟩

end Geo06.OrientedCompactTopCohomology

universe v8_closure_635bf3657b4822dc_u0
theorem _root_.«Geo06».«OrientedCompactTopCohomology».«exact_iff_integral_zero» : _root_.«Specs».«Geo06».«OrientedCompactTopCohomology».«exact_iff_integral_zeroType».{v8_closure_635bf3657b4822dc_u0} :=
  @_root_.«Geo06».«OrientedCompactTopCohomology».«exact_iff_integral_zero_conditional».{v8_closure_635bf3657b4822dc_u0}
theorem _root_.«Geo06».«OrientedCompactTopCohomology».«top_degree» : _root_.«Specs».«Geo06».«OrientedCompactTopCohomology».«top_degreeType».{v8_closure_635bf3657b4822dc_u0} :=
  @_root_.«Geo06».«OrientedCompactTopCohomology».«top_degree_conditional».{v8_closure_635bf3657b4822dc_u0}
theorem _root_.«Geo06».«OrientedCompactTopCohomology».«zero_dimension» : _root_.«Specs».«Geo06».«OrientedCompactTopCohomology».«zero_dimensionType».{v8_closure_635bf3657b4822dc_u0} :=
  @_root_.«Geo06».«OrientedCompactTopCohomology».«zero_dimension_conditional».{v8_closure_635bf3657b4822dc_u0}
