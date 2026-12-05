import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DegreeIntegralScalar
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.OrientedCompactTopCohomology
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrdinaryStokes
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.CompactSupport
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedCompactTopCohomology
/-! The real integration scalar for a proper smooth map. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace Geo06.DegreeIntegralScalar

open Specs.Geo06.DegreeIntegralScalar
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)
open Specs.Geo06.OrientedIntegration (integralValue)
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.BoundaryData SmoothManifolds.BundleOperationsData
  SmoothManifolds.ExteriorData SmoothManifolds.ExteriorDerivativeData
  SmoothManifolds.OrientationData SmoothManifolds.LocalIntegrationData
  SmoothManifolds.CompactSupportData SmoothManifolds.CompactSupportResults
  SmoothManifolds.MayerVietorisData SmoothManifolds.ExteriorDerivativeResults

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

private theorem compactTopForm_eq {n : ℕ} {a : ModelKind} {M : Type u}
    [TopologicalSpace M] {S : SmoothManifold n a M} {η ξ : CompactTopForm S}
    (h : η.field = ξ.field) : η = ξ := by
  cases η
  cases ξ
  cases h
  rfl

section Integration

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {C : CotangentBundle S} {B : ∀ k, FormBundle C k}
  {K : CanonicalCalculus C B} (D : CompactCalculus K.val ⊤)

private theorem inclusion_regular (k : ℕ) (x : D.complex.Obj k) :
    IsRegularField C ⊤ k (D.inclusion.map k x).val :=
  smooth_regular C k (B k) _ ⊤
    ((K.val.mem_forms k _).mp (D.inclusion.map k x).property)

private def asTopForm (x : D.complex.Obj n) : CompactTopForm S where
  field := (D.inclusion.map n x).val
  continuous := (Geo06.OrientedIntegration.continuous_top_form_iff C _).mpr
    (regular_continuous C n ⊤ _ (inclusion_regular D n x))
  compact_support := (inclusion_support D n x).1

private def integration (o : Orientation S) : D.complex.Obj n →ₗ[ℝ] ℝ where
  toFun x := integralValue o (asTopForm D x)
  map_add' x y :=
    (Geo06.OrientedIntegration.integral_spec o).1 _ _ _
      (congrArg Subtype.val (map_add (D.inclusion.map n) x y))
  map_smul' r x :=
    (Geo06.OrientedIntegration.integral_spec o).2.1 r _ _
      (congrArg Subtype.val (map_smul (D.inclusion.map n) r x))

private theorem integration_zero_of_exact (o : Orientation S)
    (hS : intrinsicBoundary S = ∅) (x : D.complex.Obj n) (hx : x ∈ D.complex.exact n) :
    integration D o x = 0 := by
  cases n with
  | zero =>
    have hx0 : x = 0 := hx
    rw [hx0, map_zero]
  | succ k =>
    obtain ⟨y, rfl⟩ := hx
    let β := D.inclusion.map k y
    have hr : IsRegularField C 1 k β.val :=
      regularField_mono C k le_top (inclusion_regular D k y)
    obtain ⟨T, _, q, _, _, _, η, ξ, hη, _, hEq⟩ :=
      Geo06.OrdinaryStokes.stokes S C o β.val hr (inclusion_support D k y).1
    have hd : (asTopForm D (D.complex.d k y)).field =
        Specs.Geo06.ExteriorDerivative.exteriorDerivativeValue C k β.val := by
      change (D.inclusion.map (k + 1) (D.complex.d k y)).val = _
      rw [← D.inclusion.comm]
      change K.val.D k β.val = _
      rw [K.property]
    change integralValue o (asTopForm D (D.complex.d k y)) = 0
    rw [compactTopForm_eq (hd.trans hη.symm), hEq]
    exact Geo06.OrdinaryStokes.empty_boundary_integral S T q hS ξ

/-- Stokes makes integration independent of the closed representative. -/
private def cohomologyIntegral (o : Orientation S) (hS : intrinsicBoundary S = ∅) :
    D.complex.H n →ₗ[ℝ] ℝ :=
  (D.complex.boundaries n).liftQ ((integration D o).comp (D.complex.closed n).subtype)
    (fun x hx => integration_zero_of_exact D o hS x.val hx)

end Integration

theorem exists_unit_integral_conditional
    (htop : Specs.Geo06.OrientedCompactTopCohomology.top_degreeType.{u}) :
    exists_unit_integralType.{u} := by
  classical
  intro n a N _ _ T hT q A
  choose E hE using fun k => Geo06.DifferentialForms.exists_formBundle A k
  let J := Geo06.DeRhamComplex.canonicalCalculus A E
  let G := supportedCalculus J.val ⊤
  obtain ⟨e, he⟩ := htop T hT q A E J G
  obtain ⟨z, hz⟩ := G.complex.class_surjective n (e.symm 1)
  obtain ⟨hz', η, hη, hInt⟩ := he z.val
  have hclass : G.complex.classOf n ⟨z.val, hz'⟩ = e.symm 1 := hz
  refine ⟨η, hη ▸ inclusion_regular G n z.val, ?_⟩
  rw [← hInt, hclass, e.apply_symm_apply]

theorem real_scalar_exists_unique_conditional
    (htop : Specs.Geo06.OrientedCompactTopCohomology.top_degreeType.{u}) :
    real_scalar_exists_uniqueType.{u} := by
  classical
  intro n a b M N _ _ _ S T hS hT o q A f hf hp
  obtain ⟨C, B, ⟨K⟩⟩ := Geo06.DeRhamComplex.manifold_calculus_exists S
  choose E hE using fun k => Geo06.DifferentialForms.exists_formBundle A k
  let J := Geo06.DeRhamComplex.canonicalCalculus A E
  let D := supportedCalculus K.val ⊤
  let G := supportedCalculus J.val ⊤
  let : T2Space N := T.topologicalManifold.hausdorff
  let : LocallyCompactSpace N :=
    SmoothManifolds.TopologicalManifold.locallyCompactSpace T.topologicalManifold
  have hproper : IsProperMap f :=
    isProperMap_iff_isCompact_preimage.mpr ⟨continuous_iff_continuousAt.mpr
      (fun p => (hf p).1), fun {_} hc => hp _ hc⟩
  let L := Specs.Geo06.TangentDifferential.differentialValue S T f hf
  have hL := Geo06.TangentDifferential.differential_spec S T f hf
  let P := properPullChain D G f hf hproper L hL
  obtain ⟨e, he⟩ := htop T hT q A E J G
  -- Transport the pullback integral to a linear functional on the real line.
  let ℓ := (cohomologyIntegral D o hS).comp (P.onH n)
  let φ := ℓ.comp e.symm.toLinearMap
  have hφ (t : ℝ) : φ t = φ 1 * t := calc
    φ t = φ (t • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = t * φ 1 := by rw [map_smul, smul_eq_mul]
    _ = φ 1 * t := mul_comm _ _
  have formula (η : CompactTopForm T) (hη : IsRegularField A ⊤ n η.field) :
      ∃ ξ : CompactTopForm S,
        ξ.field = Specs.Geo06.FormPullback.smoothPullbackValue S T f hf η.field ∧
        integralValue o ξ = φ 1 * integralValue q η := by
    let ω : J.val.forms n :=
      ⟨η.field, (J.val.mem_forms n _).mpr
        ((Geo06.DifferentialForms.smooth_iff_regular A n (E n) _).mpr hη)⟩
    obtain ⟨x, hx⟩ :=
      (G.range n ω).mp ⟨η.compact_support, Set.subset_univ _⟩
    have hfield : (G.inclusion.map n x).val = η.field := congrArg Subtype.val hx
    refine ⟨asTopForm D (P.map n x), ?_, ?_⟩
    · change (D.inclusion.map n (P.map n x)).val = _
      rw [properPull_field D G f hf hproper L hL n x, hfield]
      rfl
    · obtain ⟨hclosed, η', hη', hInt⟩ := he x
      have hclass : e (G.complex.classOf n ⟨x, hclosed⟩) = integralValue q η :=
        (compactTopForm_eq (hη'.trans hfield) : η' = η) ▸ hInt
      calc
        integralValue o (asTopForm D (P.map n x)) =
            ℓ (G.complex.classOf n ⟨x, hclosed⟩) := rfl
        _ = φ (integralValue q η) := by
          rw [← hclass]
          change _ = ℓ (e.symm (e _))
          rw [e.symm_apply_apply]
        _ = φ 1 * integralValue q η := hφ _
  refine ⟨φ 1, formula, ?_⟩
  intro r hr
  obtain ⟨η, hη, hOne⟩ := exists_unit_integral_conditional htop T hT q A
  obtain ⟨ξ, hξ, hEq⟩ := hr η hη
  obtain ⟨ξ', hξ', hEq'⟩ := formula η hη
  have hSame : ξ = ξ' := compactTopForm_eq (hξ.trans hξ'.symm)
  rw [hOne, mul_one] at hEq hEq'
  exact hEq.symm.trans (hSame ▸ hEq')

end Geo06.DegreeIntegralScalar

universe v8_closure_6d04f2a3b7a541dc_u0
theorem _root_.«Geo06».«DegreeIntegralScalar».«exists_unit_integral» : _root_.«Specs».«Geo06».«DegreeIntegralScalar».«exists_unit_integralType».{v8_closure_6d04f2a3b7a541dc_u0} :=
  @_root_.«Geo06».«DegreeIntegralScalar».«exists_unit_integral_conditional».{v8_closure_6d04f2a3b7a541dc_u0} (@_root_.«Geo06».«OrientedCompactTopCohomology».«top_degree».{v8_closure_6d04f2a3b7a541dc_u0})
theorem _root_.«Geo06».«DegreeIntegralScalar».«real_scalar_exists_unique» : _root_.«Specs».«Geo06».«DegreeIntegralScalar».«real_scalar_exists_uniqueType».{v8_closure_6d04f2a3b7a541dc_u0} :=
  @_root_.«Geo06».«DegreeIntegralScalar».«real_scalar_exists_unique_conditional».{v8_closure_6d04f2a3b7a541dc_u0} (@_root_.«Geo06».«OrientedCompactTopCohomology».«top_degree».{v8_closure_6d04f2a3b7a541dc_u0})
