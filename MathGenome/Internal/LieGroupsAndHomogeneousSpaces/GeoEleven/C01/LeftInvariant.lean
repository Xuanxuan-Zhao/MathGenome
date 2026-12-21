import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.SmoothTangentFamilies
import Mathlib.Geometry.Manifold.GroupLieAlgebra
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LeftInvariant

open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.LeftInvariant

/-- A field is left invariant when every left translation relates it to itself. -/
def IsLeftInvariant : IsLeftInvariantType := @IsLeftInvariantValue

theorem contMDiff_leftInvariantExtension : contMDiff_leftInvariantExtensionType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  let I := 𝓘(ℝ, E)
  let atIdentity (v : E) : TangentBundle I G := ⟨1, v⟩
  have hFiber : ContMDiff I I.tangent ∞ atIdentity := by
    intro v
    apply Bundle.contMDiffAt_totalSpace.mpr
    let e := trivializationAt E (TangentSpace I : G → Type _) (1 : G)
    change ContMDiffAt I I ∞ (fun _ : E => (1 : G)) v ∧
      ContMDiffAt I I ∞ (fun w : E => (e (atIdentity w)).2) v
    refine ⟨contMDiffAt_const, ?_⟩
    have hmem : (1 : G) ∈ e.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) 1
    let A : E →L[ℝ] E := (e.continuousLinearMapAt ℝ 1).comp
      (tangentSpaceCastModel I (1 : G)).symm.toContinuousLinearMap
    have hcoord : (fun w : E => (e (atIdentity w)).2) =
        A := by
      funext w
      exact (e.continuousLinearMapAt_apply_of_mem ℝ hmem w).symm
    rw [hcoord]
    exact A.contDiff.contMDiff.contMDiffAt
  let lift (p : E × G) : G × TangentBundle I G := (p.2, atIdentity p.1)
  have hLift : ContMDiff (I.prod I) (I.prod I.tangent) ∞ lift :=
    contMDiff_snd.prodMk (hFiber.comp contMDiff_fst)
  have hFamily := (GeoEleven.contMDiff_tangentMapFamily
    (contMDiff_mul I ∞ : ContMDiff (I.prod I) I ∞ (fun p : G × G => p.1 * p.2))).comp hLift
  let sectionOverProduct (p : E × G) : TangentBundle I G :=
    ⟨p.2 * 1, mfderiv I I (p.2 * ·) 1 p.1⟩
  change ContMDiff (I.prod I) I.tangent ∞ sectionOverProduct at hFamily
  have hSection : sectionOverProduct =
      (fun p : E × G => (⟨p.2, mfderiv I I (p.2 * ·) 1 p.1⟩ : TangentBundle I G)) := by
    funext p
    exact Bundle.TotalSpace.ext (mul_one p.2) HEq.rfl
  rw [hSection] at hFamily
  exact hFamily

theorem leftInvariantExtension : leftInvariantExtensionType := by
  intro E G _ _ _ _ _ _ _ _ _ _ v
  let I := 𝓘(ℝ, E)
  change Specs.GeoEleven.Fields.SmoothFieldValue I (mulInvariantVectorField v) ∧
    IsLeftInvariant (mulInvariantVectorField v)
  constructor
  · let fixedVector : G → E := fun _ => v
    have hFixed : ContMDiff I I ∞ fixedVector := contMDiff_const
    exact (contMDiff_leftInvariantExtension (E := E) (G := G)).comp
      (hFixed.prodMk contMDiff_id)
  · intro g h
    change mfderiv I I (g * ·) h (mfderiv I I (h * ·) 1 v) =
      mfderiv I I ((g * h) * ·) 1 v
    have hcomp : (fun x : G => (g * h) * x) = (g * ·) ∘ (h * ·) :=
      funext (mul_assoc g h)
    rw [hcomp]
    have hd (a x : G) : MDifferentiableAt I I (a * ·) x :=
      (contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)
    exact (mfderiv_comp_apply_of_eq (1 : G) (hd g h) (hd h 1) (mul_one h) v).symm

theorem leftInvariantCorrespondence : leftInvariantCorrespondenceType := by
  intro E G _ _ _ _ _ _ _ _ _ _
  let I := 𝓘(ℝ, E)
  let extend : TangentSpace I (1 : G) →ₗ[ℝ] ((g : G) → TangentSpace I g) :=
    { toFun := mulInvariantVectorField
      map_add' := mulInvariantVectorField_add
      map_smul' := mulInvariantVectorField_smul }
  have heval (v : TangentSpace I (1 : G)) : extend v 1 = v := by
    change mfderiv I I ((1 : G) * ·) 1 v = v
    rw [show ((1 : G) * ·) = id from funext one_mul, mfderiv_id]
    rfl
  have hrecover (X : (g : G) → TangentSpace I g) (hX : IsLeftInvariant X) :
      extend (X 1) = X := by
    funext g
    exact (hX g 1).trans (congrArg X (mul_one g))
  refine ⟨LinearMap.range extend, ?_, ?_⟩
  · intro X
    rw [LinearMap.mem_range]
    constructor
    · rintro ⟨v, rfl⟩
      exact leftInvariantExtension (E := E) v
    · rintro ⟨_, hX⟩
      exact ⟨X 1, hrecover X hX⟩
  · let e : LinearMap.range extend ≃ₗ[ℝ] TangentSpace I (1 : G) :=
      { toFun := fun X => X.val 1
        invFun := fun v => ⟨extend v, LinearMap.mem_range_self extend v⟩
        left_inv := by
          intro X
          obtain ⟨v, hv⟩ := LinearMap.mem_range.mp X.property
          apply Subtype.ext
          change extend (X.val 1) = X.val
          rw [← hv, heval]
        right_inv := heval
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact ⟨e, fun _ => rfl, fun _ _ => rfl⟩

end GeoEleven
