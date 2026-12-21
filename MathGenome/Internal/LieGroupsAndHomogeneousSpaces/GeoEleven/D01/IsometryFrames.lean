import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C06.RiemannianDefs
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.IsometryFrames
import Mathlib.Algebra.Group.MinimalAxioms

open scoped ContDiff Manifold

namespace GeoEleven

open Specs.GeoEleven.IsometryFrames
open Specs.GeoEleven.RiemannianDefs

/-- Smooth Riemannian self-isometries for a fixed metric. -/
abbrev isometryGroup : isometryGroupType := @isometryGroupValue

/-- Regard an isometry as a point of the compact-open mapping space. -/
abbrev isometryContinuousMap : isometryContinuousMapType := @isometryContinuousMapValue

instance isometryCompactOpenTopology : isometryCompactOpenTopologyType :=
  @isometryCompactOpenTopologyValue

/-- Invertible real frames at one point. -/
abbrev linearFrameAt : linearFrameAtType := @linearFrameAtValue

/-- All invertible frames in the tangent bundle. -/
abbrev linearFrameBundle : linearFrameBundleType := @linearFrameBundleValue

/-- The derivative of a diffeomorphism acts on frames by postcomposition. -/
noncomputable abbrev diffeomorphFrameLift : diffeomorphFrameLiftType :=
  @diffeomorphFrameLiftValue

/-- The action of an isometry on an arbitrary invertible frame. -/
noncomputable abbrev isometryFrameLift : isometryFrameLiftType := @isometryFrameLiftValue

/-- Evaluate the lifted isometry at a fixed frame. -/
noncomputable abbrev isometryFrameEvaluation : isometryFrameEvaluationType :=
  @isometryFrameEvaluationValue

section Group

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
  {g : RiemannianMetricData (M := M) I}

omit [IsManifold I ∞ M] in
private theorem pullback_refl (b : TangentBilinearForm (M := M) I) :
    pullbackTangentForm (Diffeomorph.refl I M ∞) b = b := by
  funext x
  ext v w
  change b x (mfderiv I I id x v) (mfderiv I I id x w) = b x v w
  rw [mfderiv_id]
  rfl

omit [IsManifold I ∞ M] in
private theorem pullback_trans (f h : Diffeomorph I I M M ∞)
    (b : TangentBilinearForm (M := M) I) :
    pullbackTangentForm (I := I) (J := I) (f.trans h) b =
      pullbackTangentForm (I := I) (J := I) f (pullbackTangentForm (I := I) h b) := by
  funext x
  ext v w
  change b (h (f x)) (mfderiv I I (h ∘ f) x v) (mfderiv I I (h ∘ f) x w) =
    b (h (f x)) (mfderiv I I h (f x) (mfderiv I I f x v))
      (mfderiv I I h (f x) (mfderiv I I f x w))
  rw [mfderiv_comp x (h.contMDiff.mdifferentiableAt (by simp))
    (f.contMDiff.mdifferentiableAt (by simp))]
  rfl

private theorem pullback_symm (f : isometryGroup g) :
    pullbackTangentForm f.val.symm g.inner = g.inner := by
  calc
    pullbackTangentForm f.val.symm g.inner =
        pullbackTangentForm f.val.symm (pullbackTangentForm f.val g.inner) :=
      congrArg (pullbackTangentForm f.val.symm) f.property.symm
    _ = pullbackTangentForm (f.val.symm.trans f.val) g.inner :=
      (pullback_trans f.val.symm f.val g.inner).symm
    _ = g.inner := by rw [Diffeomorph.symm_trans_self, pullback_refl]

private noncomputable def identityIsometry (g : RiemannianMetricData (M := M) I) :
    isometryGroup g :=
  ⟨Diffeomorph.refl I M ∞, pullback_refl g.inner⟩

private noncomputable def composeIsometries (f h : isometryGroup g) : isometryGroup g :=
  ⟨h.val.trans f.val, by
    change pullbackTangentForm (h.val.trans f.val) g.inner = g.inner
    rw [pullback_trans]
    exact (congrArg (pullbackTangentForm h.val) f.property).trans h.property⟩

private noncomputable def inverseIsometry (f : isometryGroup g) : isometryGroup g :=
  ⟨f.val.symm, pullback_symm f⟩

/-- Isometries form a group under composition of the underlying diffeomorphisms. -/
noncomputable instance isometryGroupInstance : Group (isometryGroup g) :=
  letI : One (isometryGroup g) := ⟨identityIsometry g⟩
  letI : Mul (isometryGroup g) := ⟨composeIsometries⟩
  letI : Inv (isometryGroup g) := ⟨inverseIsometry⟩
  Group.ofLeftAxioms
    (fun _ _ _ => Subtype.ext (Diffeomorph.ext fun _ => rfl))
    (fun _ => Subtype.ext (Diffeomorph.ext fun _ => rfl))
    (fun f => Subtype.ext (Diffeomorph.self_trans_symm f.val))

@[simp]
theorem isometryGroup_val_one : (1 : isometryGroup g).val = Diffeomorph.refl I M ∞ := rfl

@[simp]
theorem isometryGroup_val_mul (f h : isometryGroup g) :
    (f * h).val = h.val.trans f.val := rfl

@[simp]
theorem isometryGroup_val_inv (f : isometryGroup g) : (f⁻¹).val = f.val.symm := rfl

theorem isometryGroupOperations : isometryGroupOperationsType := by
  intro E M H _ _ _ _ _ I _ g
  exact ⟨inferInstance, isometryGroup_val_one, isometryGroup_val_mul, isometryGroup_val_inv⟩

theorem isometryFrameLift_preservesGram : isometryFrameLift_preservesGramType := by
  intro E M H _ _ _ _ _ I _ g f v a b
  exact congrArg (fun B : TangentBilinearForm (M := M) I => B v.1 (v.2 a) (v.2 b))
    f.property

end Group

end GeoEleven
