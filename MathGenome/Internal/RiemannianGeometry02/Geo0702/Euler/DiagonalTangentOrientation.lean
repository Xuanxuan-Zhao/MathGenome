import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.DiagonalTangentOrientation
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Integration.EmbeddedBoundary

set_option autoImplicit false

noncomputable section

namespace Geo0702.Euler.DiagonalTangentOrientation

open Set Bundle
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.OrientationData
open P202.ConnectionData (tangentBundle)
open P202.MetricData (tangentStructure tangentRealization)
open Geo0702.FrameData (BundleOrientation)

universe u v w

private theorem existsOrientationOfRay {V : Type v} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {n : ℕ} (hdim : Module.finrank ℝ V = n)
    (r : Module.Ray ℝ (⋀[ℝ]^n V)) :
    ∃ a : _root_.Orientation ℝ V (Fin n),
      ∀ b : Module.Basis (Fin n) ℝ V,
        b.orientation = a ↔ IsPositive r (exteriorPower.ιMulti ℝ n b) := by
  obtain ⟨a, ha, _⟩ :=
    SmoothManifolds.EmbeddedBoundaryResults.determinant_duality n hdim
      (LinearEquiv.refl ℝ V) r
  exact ⟨a, fun b => by simpa only [LinearEquiv.refl_symm, LinearEquiv.refl_apply] using ha b⟩

private theorem isPositive_map_iff {V : Type v} {W : Type w}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : V ≃ₗ[ℝ] W) (r : Module.Ray ℝ V) (x : V) :
    IsPositive (Module.Ray.map L r) (L x) ↔ IsPositive r x := by
  constructor
  · rintro ⟨hx, hr⟩
    have hx' := L.map_ne_zero_iff.mp hx
    refine ⟨hx', (Module.Ray.map L).injective ?_⟩
    rw [Module.Ray.map_apply]
    exact hr
  · rintro ⟨hx, rfl⟩
    exact ⟨L.map_ne_zero_iff.mpr hx, (Module.Ray.map_apply L x hx).symm⟩

private theorem existsPositiveModelBasis {n : ℕ} (hn : 0 < n)
    (r : Module.Ray ℝ (⋀[ℝ]^n (Euclidean n))) :
    ∃ e : Module.Basis (Fin n) ℝ (Euclidean n),
      IsPositive r (exteriorPower.ιMulti ℝ n e) := by
  have hdim : Module.finrank ℝ (Euclidean n) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨a, ha⟩ := existsOrientationOfRay hdim r
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let b := (Pi.basisFun ℝ (Fin n)).adjustToOrientation a
  exact ⟨b, (ha b).mp (Module.Basis.orientation_adjustToOrientation _ _)⟩

private theorem existsTangentOrientations {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (o : Orientation S) (p : M) :
    ∃ a : _root_.Orientation ℝ (TangentSpace S p) (Fin n),
      ∀ b : Module.Basis (Fin n) ℝ (TangentSpace S p),
        Module.Basis.orientation (R := ℝ) (M := TangentSpace S p) (ι := Fin n) b = a ↔
          IsPositive (o.val p) (exteriorPower.ιMulti ℝ n b) := by
  letI : FiniteDimensional ℝ (TangentSpace S p) := (SmoothManifolds.tangent_dimension S p).1
  exact existsOrientationOfRay (SmoothManifolds.tangent_dimension S p).2 (o.val p)

private theorem positiveLocalFrame {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (hn : 0 < n) (o : Orientation S) (p : M) :
    ∃ (U : Set M) (hU : IsOpen U) (_ : p ∈ U) (b : LocalFrame (tangentBundle S) U hU),
      ∀ x : U, IsPositive (o.val x.val) (exteriorPower.ιMulti ℝ n (b.basis x)) := by
  obtain ⟨c, hc, hp⟩ := S.smoothStructure.property.1.1 p
  let K := (tangentStructure S).fiberCoordinates
  let R := tangentRealization S
  let i : SmoothManifolds.BundleOperationsData.TangentIndex S := ⟨c, hc⟩
  let ray (x : c.source) := Module.Ray.map (determinantCoordinates K c hc x) (o.val x.val)
  let p' : c.source := ⟨p, hp⟩
  let V : Set c.source := {x | ray x = ray p'}
  let U : Set M := Subtype.val '' V
  have hV : IsOpen V := (o.property K c hc).isOpen_fiber (ray p')
  have hU : IsOpen U := c.open_source.isOpenMap_subtype_val _ hV
  have hpU : p ∈ U := ⟨p', rfl, rfl⟩
  let x' (x : U) : c.source := ⟨x.val, by
    obtain ⟨y, _, hy⟩ := x.property
    exact hy ▸ y.property⟩
  have hray (x : U) : ray (x' x) = ray p' := by
    obtain ⟨y, hy, hval⟩ := x.property
    have he : x' x = y := Subtype.ext hval.symm
    rw [he]
    exact hy
  obtain ⟨e, he⟩ := existsPositiveModelBasis hn (ray p')
  let L (x : U) := K.equiv c hc x.val (x' x).property
  let b : LocalFrame (tangentBundle S) U hU :=
    { section_ := fun j x => (L x).symm (e j)
      basis := fun x => e.map (L x).symm
      basis_eq := fun _ _ => Module.Basis.map_apply _ _ _
      smooth := by
        intro j x
        have hx : x.val ∈ (tangentBundle S).baseSet i := (R.baseSet i).symm ▸ (x' x).property
        apply SmoothManifolds.Frames.smoothAt_of_sectionCoordinates
          (tangentBundle S) U hU i _ x hx
        apply (SmoothManifolds.FrameData.VectorSmoothAt.const _ (e j) x).congr
        apply Filter.Eventually.of_forall
        intro y
        symm
        exact (R.coordinates i y.val (x' y).property ((L y).symm (e j))).trans
          ((L y).apply_symm_apply (e j)) }
  refine ⟨U, hU, hpU, b, fun x => ?_⟩
  apply (isPositive_map_iff (determinantCoordinates K c hc (x' x)) (o.val x.val) _).mp
  change IsPositive (ray (x' x))
    (determinantCoordinates K c hc (x' x) (exteriorPower.ιMulti ℝ n (e.map (L x).symm)))
  rw [hray]
  have hw : determinantCoordinates K c hc (x' x)
      (exteriorPower.ιMulti ℝ n (e.map (L x).symm)) = exteriorPower.ιMulti ℝ n e := by
    change exteriorPower.map n (L x).toLinearMap
        (exteriorPower.ιMulti ℝ n (e.map (L x).symm)) = _
    rw [exteriorPower.map_apply_ιMulti]
    congr 1
    funext j
    exact (L x).apply_symm_apply (e j)
  rwa [hw]

/-- The intrinsic orientation induces the matching orientation of the realized tangent bundle. -/
theorem tangentOrientation :
    Specs.Geo0702.Euler.DiagonalTangentOrientation.tangentOrientationType.{u} := by
  intro n M _ S hn o
  classical
  choose a ha using existsTangentOrientations o
  refine ⟨⟨a, ?_⟩, ha⟩
  intro p
  obtain ⟨U, hU, hp, b, hb⟩ := positiveLocalFrame hn o p
  exact ⟨U, hU, hp, b, fun x => (ha x.val (b.basis x)).mpr (hb x)⟩

end Geo0702.Euler.DiagonalTangentOrientation
