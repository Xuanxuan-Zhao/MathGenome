import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Fields
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.Diffeomorph

open scoped ContDiff Manifold

namespace Specs.GeoEleven.AffineDefs

noncomputable section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

/-- Smooth sections of the tangent bundle, with pointwise real module operations. -/
abbrev SmoothVectorFieldValue (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] :=
  ContMDiffSection I E ∞ (TangentSpace (M := M) I)

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
  {J : ModelWithCorners ℝ F K} [IsManifold J ∞ N]

/-- Pointwise multiplication of a smooth vector field by a smooth real-valued function. -/
def scaleFieldValue (f : C^∞⟮I, M; ℝ⟯) (X : SmoothVectorFieldValue (M := M) I) :
    SmoothVectorFieldValue (M := M) I :=
  ⟨fun x ↦ f x • X x, f.contMDiff.smul_section X.contMDiff⟩

/-- The real-valued derivative of a smooth function in the direction of a smooth field. -/
def fieldDerivativeValue (X : SmoothVectorFieldValue (M := M) I) (f : C^∞⟮I, M; ℝ⟯) :
    C^∞⟮I, M; ℝ⟯ := by
  refine ⟨fun x ↦ mfderiv I 𝓘(ℝ) f x (X x), ?_⟩
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ)).comp
    ((f.contMDiff.contMDiff_tangentMap (by simp)).comp X.contMDiff)

/-- An affine connection is bilinear over the reals, is smooth-function-linear in the
direction field, and obeys the Leibniz rule in the differentiated field. -/
structure AffineConnectionData (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] where
  cov : SmoothVectorFieldValue (M := M) I →ₗ[ℝ]
    SmoothVectorFieldValue (M := M) I →ₗ[ℝ] SmoothVectorFieldValue (M := M) I
  scale_left (f : C^∞⟮I, M; ℝ⟯) (X Y : SmoothVectorFieldValue (M := M) I) :
    cov (scaleFieldValue f X) Y = scaleFieldValue f (cov X Y)
  leibniz (f : C^∞⟮I, M; ℝ⟯) (X Y : SmoothVectorFieldValue (M := M) I) :
    cov X (scaleFieldValue f Y) =
      scaleFieldValue (fieldDerivativeValue X f) Y + scaleFieldValue f (cov X Y)

/-- The type of affine connections on the given manifold. -/
abbrev AffineConnectionValue : type_of% @AffineConnectionData := @AffineConnectionData

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- The intrinsic Lie bracket of smooth vector fields, as a smooth section. -/
def smoothFieldBracketValue (X Y : SmoothVectorFieldValue (M := M) I) :
    SmoothVectorFieldValue (M := M) I := by
  refine ⟨Fields.fieldBracketValue I X Y, ?_⟩
  have h : minSmoothness ℝ ((⊤ : ℕ∞) + 1) ≤ (⊤ : ℕ∞) := by simp
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have : IsManifold I (∞ + 1) M := by
    simpa using (inferInstance : IsManifold I ∞ M)
  exact ContDiff.mlieBracket_vectorField X.contMDiff Y.contMDiff h

/-- Torsion evaluated on two smooth vector fields. -/
def affineTorsionValue (conn : AffineConnectionValue (M := M) I)
    (X Y : SmoothVectorFieldValue (M := M) I) :
    SmoothVectorFieldValue (M := M) I :=
  conn.cov X Y - conn.cov Y X - smoothFieldBracketValue X Y

/-- Curvature with the sign of the commutator of covariant derivatives. -/
def affineCurvatureValue (conn : AffineConnectionValue (M := M) I)
    (X Y Z : SmoothVectorFieldValue (M := M) I) :
    SmoothVectorFieldValue (M := M) I :=
  conn.cov X (conn.cov Y Z) - conn.cov Y (conn.cov X Z) - conn.cov (smoothFieldBracketValue X Y) Z

end FiniteDimensional

/-- Pushforward by a diffeomorphism, obtained by applying its differential over the inverse
image of each point. -/
def pushforwardFieldValue (φ : M ≃ₘ^∞⟮I, J⟯ N) (X : SmoothVectorFieldValue (M := M) I) :
    SmoothVectorFieldValue (M := N) J := by
  refine ⟨fun y ↦ mfderiv I J φ (φ.symm y) (X (φ.symm y)), ?_⟩
  have hs := ((φ.contMDiff.contMDiff_tangentMap (m := ∞) (by simp)).comp
    X.contMDiff).comp φ.symm.contMDiff
  refine hs.congr ?_
  intro y
  exact Bundle.TotalSpace.ext (φ.apply_symm_apply y).symm (heq_of_eq rfl)

/-- A diffeomorphism preserves the connections when its pushforward commutes with
covariant differentiation. -/
def PreservesAffineConnectionValue (φ : M ≃ₘ^∞⟮I, J⟯ N)
    (conn : AffineConnectionValue (M := M) I) (conn' : AffineConnectionValue (M := N) J) : Prop :=
  ∀ X Y : SmoothVectorFieldValue (M := M) I,
    pushforwardFieldValue φ (conn.cov X Y) = conn'.cov (pushforwardFieldValue φ X)
      (pushforwardFieldValue φ Y)

/-- Invariance under a family of acting diffeomorphisms. In a group action the family
is indexed by the group, with one diffeomorphism for each element. -/
def InvariantAffineConnectionValue {A : Type*} (act : A → M ≃ₘ^∞⟮I, I⟯ M)
    (conn : AffineConnectionValue (M := M) I) : Prop :=
  ∀ a : A, PreservesAffineConnectionValue (act a) conn conn

/-- The pushforward is related to the original field by the differential of the
diffeomorphism. -/
def pushforwardField_relatedType : Prop :=
  ∀ {E H M F K N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
    [TopologicalSpace N] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {J : ModelWithCorners ℝ F K} [IsManifold J ∞ N]
    (φ : M ≃ₘ^∞⟮I, J⟯ N) (X : SmoothVectorFieldValue (M := M) I),
    Fields.FieldsRelatedValue I J φ X (pushforwardFieldValue φ X)

set_option linter.checkUnivs false

def SmoothVectorFieldType := type_of% @SmoothVectorFieldValue
def scaleFieldType := type_of% @scaleFieldValue
def fieldDerivativeType := type_of% @fieldDerivativeValue
def AffineConnectionType := type_of% @AffineConnectionData
def smoothFieldBracketType := type_of% @smoothFieldBracketValue
def affineTorsionType := type_of% @affineTorsionValue
def affineCurvatureType := type_of% @affineCurvatureValue
def pushforwardFieldType := type_of% @pushforwardFieldValue
def PreservesAffineConnectionType := type_of% @PreservesAffineConnectionValue
def InvariantAffineConnectionType := type_of% @InvariantAffineConnectionValue

end

end Specs.GeoEleven.AffineDefs
