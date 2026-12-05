import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.EuclideanCompactCohomology
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.CompactFormComplex
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.DeRhamComplex
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.OrientedIntegration
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.DeRham.CompactSupportEuclidean

/-! Compactly supported cohomology in the standard coordinates of Euclidean space. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace Geo06.EuclideanCompactCohomology

open Set SmoothManifolds.ModelData SmoothManifolds.AtlasData
  SmoothManifolds.BundleOperationsData SmoothManifolds.ExteriorData
  SmoothManifolds.TangentBundleData SmoothManifolds.OrientationData
  SmoothManifolds.OrientationResults SmoothManifolds.LocalIntegrationData
  SmoothManifolds.CompactSupportData SmoothManifolds.DeRhamData
  SmoothManifolds.EuclideanCompactData SmoothManifolds.ExteriorDerivativeResults
open Specs.Geo06.DeRhamComplex (CanonicalCalculus)
open Specs.Geo06.EuclideanCompactCohomology

attribute [local irreducible] SmoothManifolds.TangentData.smoothGermAlgebra
  SmoothManifolds.TangentData.pointDerivations

universe u

private theorem identity_presentation (n : ℕ) :
    ∃ P : Presentation n (ModelSpace n .euclidean), P.chart = OpenPartialHomeomorph.refl _ := by
  let c : ModelChart n .euclidean (ModelSpace n .euclidean) := OpenPartialHomeomorph.refl _
  have hA : IsContDiffAtlas ⊤ ({c} : Set (ModelChart n .euclidean (ModelSpace n .euclidean))) := by
    refine ⟨fun p => ⟨c, mem_singleton c, mem_univ p⟩, ?_⟩
    intro d hd e he
    obtain rfl := mem_singleton_iff.mp hd
    obtain rfl := mem_singleton_iff.mp he
    constructor <;> intro x hx <;>
      exact ⟨univ, isOpen_univ, mem_univ _, id, contDiffOn_id, fun _ _ _ => rfl⟩
  let S : SmoothManifold n .euclidean (ModelSpace n .euclidean) :=
    ⟨⟨inferInstance, inferInstance, {c}, hA.1⟩,
      ⟨SmoothManifolds.maximalExtension ⊤ {c}, SmoothManifolds.maximalExtension_isMaximal hA⟩⟩
  exact ⟨⟨S, c, SmoothManifolds.subset_maximalExtension hA (mem_singleton c), rfl, rfl⟩, rfl⟩

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

private theorem coordinate_vector_smooth (P : Presentation n M)
    (F : FiberCoordinates P.manifold) :
    IsSmoothDeterminantSection P.chart.source P.chart.open_source
      (coordinateVector F P.chart P.chart_mem) := by
  intro L d hd
  have hcoeff :
      (fun p : ↥(P.chart.source ∩ d.source) =>
        determinantCoefficient L d hd ⟨p.val, p.property.2⟩
          (coordinateVector F P.chart P.chart_mem ⟨p.val, p.property.1⟩)) =
        transitionDeterminant L P.chart d P.chart_mem hd := by
    funext p
    rw [coordinateVector_independent F L]
    exact coefficient_coordinateVector_transition L P.chart d P.chart_mem hd p
  have h := transitionDeterminant_smooth P.manifold L P.chart d P.chart_mem hd
  rw [← hcoeff] at h
  exact h

private theorem standard_orientation_exists (P : Presentation n M) :
    ∃ o : Orientation P.manifold, IsStandardOrientation P o := by
  obtain ⟨F⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists P.manifold
  let G : LocalGenerators P.manifold :=
    { index := PUnit
      domain := fun _ => P.chart.source
      isOpen_domain := fun _ => P.chart.open_source
      cover := fun p => ⟨PUnit.unit, by rw [P.source_eq]; exact mem_univ p⟩
      generator := fun _ p => coordinateVector F P.chart P.chart_mem p
      nonzero := fun _ p => coordinateVector_ne_zero F P.chart P.chart_mem p
      smooth := fun _ => coordinate_vector_smooth P F
      overlap := fun _ _ =>
        ⟨fun _ => 1, vectorSmooth_of_isLocallyConstant _ (IsLocallyConstant.const _),
          fun _ => ⟨zero_lt_one, (one_smul ℝ _).symm⟩⟩ }
  obtain ⟨o, ho, _⟩ := generators_orientation P.manifold G
  obtain ⟨s, hs, _⟩ := (signed_charts_equivalence P.manifold o.val).mp o.property
  refine ⟨o, s, hs, fun p => ?_⟩
  apply (coordinateRayEquiv F P.chart P.chart_mem p).injective
  rw [coordinateRayEquiv_apply, coordinateRayEquiv_apply]
  exact (hs F P.chart P.chart_mem p).choose_spec.trans
    (by simpa [G, signValue] using (ho PUnit.unit p).choose_spec.symm)

theorem standard_data_exists : standard_data_existsType := by
  intro n
  obtain ⟨P, hP⟩ := identity_presentation n
  obtain ⟨o, ho⟩ := standard_orientation_exists P
  obtain ⟨C, B, ⟨K⟩⟩ := Geo06.DeRhamComplex.manifold_calculus_exists P.manifold
  exact ⟨P, o, hP, ho, C, B, K, ⟨Geo06.CompactFormComplex.compactCalculus K⟩⟩

variable {P : Presentation n M} {C : CotangentBundle P.manifold}
  {B : ∀ k, FormBundle C k} {K : CanonicalCalculus C B}
  (D : CompactCalculus K.val ⊤)

private def toCompactTopForm (ω : D.complex.Obj n) : CompactTopForm P.manifold where
  field := (D.inclusion.map n ω).val
  continuous := by
    let α := D.inclusion.map n ω
    exact (Geo06.OrientedIntegration.continuous_top_form_iff C α.val).mpr
      (regular_continuous C n ⊤ α.val
        (smooth_regular C n (B n) α.val ⊤ ((K.val.mem_forms n α.val).mp α.property)))
  compact_support := ((D.range n _).mpr ⟨ω, rfl⟩).1

private theorem integral_eq_total (o : Orientation P.manifold) (ho : IsStandardOrientation P o)
    (ω : D.complex.Obj n) (η : CompactTopForm P.manifold)
    (hη : η.field = (D.inclusion.map n ω).val) :
    Specs.Geo06.OrientedIntegration.integralValue o η = totalIntegral P D ω := by
  obtain ⟨s, hs, hsign⟩ := ho
  have hsupport : sectionSupport η.field ⊆ P.chart.source := by
    rw [P.source_eq]
    exact subset_univ _
  calc
    _ = coordinateIntegral s C.tangent.fiberCoordinates P.chart P.chart_mem η.field :=
      (Geo06.OrientedIntegration.integral_spec o).2.2
        s hs C.tangent.fiberCoordinates P.chart P.chart_mem η hsupport
    _ = totalIntegral P D ω := by
      rw [hη]
      unfold coordinateIntegral totalIntegral
      congr 1
      funext z
      unfold signedCoordinateCoefficient coordinateCoefficient extendModel
      split
      · dsimp only [modelSignedCoefficient, modelCoefficient]
        split
        · rw [hsign, show signValue true = 1 from rfl, one_mul]
        · rfl
      · rfl

theorem integral_agrees : integral_agreesType.{u} := by
  intro n M _ P C B K D o ho ω
  exact ⟨toCompactTopForm D ω, rfl, integral_eq_total D o ho ω _ rfl⟩

private theorem exact_iff_primitive (k : ℕ) (ω : D.complex.Obj k) :
    ω ∈ D.complex.exact k ↔ HasCompactPrimitive K k (D.inclusion.map k ω) := by
  cases k with
  | zero =>
    change ω = 0 ↔ D.inclusion.map 0 ω = 0
    rw [← (D.inclusion.map 0).map_zero]
    exact (D.injective 0).eq_iff.symm
  | succ k =>
    change (∃ x, D.complex.d k x = ω) ↔
      ∃ η : K.val.forms k, IsCompact (sectionSupport η.val) ∧
        K.val.d k η = D.inclusion.map (k + 1) ω
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨D.inclusion.map k x, ((D.range k _).mpr ⟨x, rfl⟩).1,
        D.inclusion.comm k x⟩
    · rintro ⟨η, hη, hdiff⟩
      obtain ⟨x, hx⟩ := (D.range k η).mp ⟨hη, subset_univ _⟩
      refine ⟨x, D.injective (k + 1) ?_⟩
      rw [← D.inclusion.comm, hx]
      exact hdiff

theorem calculation : calculationType.{u} := by
  intro n M _ P C B K D o ho
  obtain ⟨hvanish, hneg, ⟨e, he⟩, hexact⟩ :=
    SmoothManifolds.EuclideanCompactResults.calculation P C B K.val D
  refine ⟨?_, ⟨e, ?_⟩, ?_⟩
  · intro k hk
    cases k with
    | ofNat k => exact hvanish k (fun h => hk (congrArg Int.ofNat h))
    | negSucc j => exact hneg j
  · intro ω η hη
    exact (he ω).trans (integral_eq_total D o ho ω.val η hη).symm
  · intro ω η hη
    have h : Specs.Geo06.OrientedIntegration.integralValue o η = 0 ↔
        ω ∈ D.complex.exact n := by
      rw [integral_eq_total D o ho ω η hη]
      exact (hexact ω).symm
    exact ⟨h, h.trans (exact_iff_primitive D n ω)⟩

end Geo06.EuclideanCompactCohomology
