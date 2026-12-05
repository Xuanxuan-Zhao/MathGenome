import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ExteriorDerivative
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.ManifoldMapClasses

/-! Pullback, restriction, and compact supports (GEO-06 C04.07). -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.FormSupport

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.ExteriorData
  _root_.SmoothManifolds.ExteriorDerivativeData _root_.SmoothManifolds.FormPullbackData
  Set TopologicalSpace
open DifferentialForms (supportValue)
open ExteriorDerivative (exteriorDerivativeValue)
open FormPullback (smoothPullbackValue finitePullbackValue TangentComparison)

universe u

/-- The bound only needs continuity of the base map and linearity in each fiber. -/
def support_pullbackType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (f : M → N), Continuous f →
    ∀ (L : ∀ p, TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
      (k : ℕ) (ω : Field T k),
      supportValue (pullbackField S T f L ω) ⊆ f ⁻¹' supportValue ω

def support_smooth_pullbackType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (f : M → N) (hf : IsSmoothMap S T f) (k : ℕ) (ω : Field T k),
    supportValue (smoothPullbackValue S T f hf ω) ⊆ f ⁻¹' supportValue ω

def support_finite_pullbackType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (f : M → N), ManifoldContDiff 1 S.smoothStructure.val T.smoothStructure.val f →
    ∀ (E : ∀ p, TangentComparison S p) (F : ∀ q, TangentComparison T q)
      (k : ℕ) (ω : Field T k),
      supportValue (finitePullbackValue S T f E F ω) ⊆ f ⁻¹' supportValue ω

def support_derivativeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : CotangentBundle S) (k : ℕ) (ω : Field S k), IsRegularField C 1 k ω →
    supportValue (exteriorDerivativeValue C k ω) ⊆ supportValue ω

/-- This is the continuous pullback on the intrinsic exterior cotangent fibers. -/
def proper_finite_pullbackType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (C : CotangentBundle S) (D : CotangentBundle T) (f : M → N),
    ManifoldContDiff 1 S.smoothStructure.val T.smoothStructure.val f →
    ManifoldMapClasses.IsProperValue f →
    ∀ (k : ℕ) (ω : Field T k), IsContinuousField D k ω → IsCompact (supportValue ω) →
      ∃! η : Field S k, IsContinuousField C k η ∧ IsCompact (supportValue η) ∧
        (∀ (E : ∀ p, TangentComparison S p) (F : ∀ q, TangentComparison T q),
          η = finitePullbackValue S T f E F ω) ∧
        ∀ hf : IsSmoothMap S T f, η = smoothPullbackValue S T f hf ω

def proper_smooth_pullbackType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N) (C : CotangentBundle S) (D : CotangentBundle T)
    (f : M → N) (hf : IsSmoothMap S T f), ManifoldMapClasses.IsProperValue f →
    ∀ (k : ℕ) (ω : Field T k), IsCompact (supportValue ω) →
      IsCompact (supportValue (smoothPullbackValue S T f hf ω)) ∧
      (IsContinuousField D k ω →
        IsContinuousField C k (smoothPullbackValue S T f hf ω)) ∧
      ∀ r : ℕ∞, IsRegularField D r k ω →
        IsRegularField C r k (smoothPullbackValue S T f hf ω)

def closed_embedded_restrictionType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {N : Type u} [TopologicalSpace N]
    {s : Set N} {t : TopologicalSpace s}
    (S : @SmoothManifold n a s t) (T : SmoothManifold m b N)
    (C : CotangentBundle S) (D : CotangentBundle T),
    letI : TopologicalSpace s := t
    IsClosed s →
    ManifoldMapClasses.IsContDiffEmbeddedInclusionValue
      S.smoothStructure.val T.smoothStructure.val 1 →
    ∀ (k : ℕ) (ω : Field T k), IsContinuousField D k ω → IsCompact (supportValue ω) →
      ∃! η : Field S k, IsContinuousField C k η ∧ IsCompact (supportValue η) ∧
        (∀ (E : ∀ p, TangentComparison S p) (F : ∀ q, TangentComparison T q),
          η = finitePullbackValue S T Subtype.val E F ω) ∧
        ∀ hi : IsSmoothMap S T Subtype.val, η = smoothPullbackValue S T Subtype.val hi ω

section Open

variable {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {U : Opens M} {R : SmoothManifold n a U}

/-- Transport by the inverse of the tangent inclusion on the open submanifold. -/
def extendByZeroValue
    (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val)
    {k : ℕ} (ω : Field R k) : Field S k := by
  classical
  exact fun p => if hp : p ∈ (U : Set M) then
    fiberPullback (V := TangentSpace S p) (W := TangentSpace R ⟨p, hp⟩)
      k (E ⟨p, hp⟩).symm.toLinearMap (ω ⟨p, hp⟩)
    else 0

end Open

abbrev extendByZeroType := type_of% @extendByZeroValue

/-- The tangent inclusion is an isomorphism for the induced smooth structure.
The atlas and smooth inclusion come from the open submanifold theorem. -/
def open_tangentType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U : Opens M} {R : SmoothManifold n a U} (hi : IsSmoothMap R S Subtype.val),
    R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val U U.isOpen) →
    ∃ E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val, ∀ p,
      (E p).toLinearMap = TangentDifferential.differentialValue R S Subtype.val hi p

def open_restriction_supportType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U : Opens M} {R : SmoothManifold n a U} (hi : IsSmoothMap R S Subtype.val)
    (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val),
    (∀ p, (E p).toLinearMap = TangentDifferential.differentialValue R S Subtype.val hi p) →
    ∀ (k : ℕ) (ω : Field S k),
      supportValue (smoothPullbackValue R S Subtype.val hi ω) =
        Subtype.val ⁻¹' supportValue ω

def open_restriction_compactType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U : Opens M} {R : SmoothManifold n a U} (hi : IsSmoothMap R S Subtype.val)
    (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val),
    (∀ p, (E p).toLinearMap = TangentDifferential.differentialValue R S Subtype.val hi p) →
    ∀ (k : ℕ) (ω : Field S k),
      IsCompact (Subtype.val ⁻¹' supportValue ω : Set U) →
      IsCompact (supportValue (smoothPullbackValue R S Subtype.val hi ω))

def extension_supportType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U : Opens M} {R : SmoothManifold n a U} (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val)
    (k : ℕ) (ω : Field R k), IsCompact (supportValue ω) →
      supportValue (extendByZeroValue E ω) = Subtype.val '' supportValue ω ∧
        IsCompact (supportValue (extendByZeroValue E ω))

/-- Orders zero, one and infinity give continuous, C¹ and smooth extension. -/
def extension_regularType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U : Opens M} {R : SmoothManifold n a U} (hi : IsSmoothMap R S Subtype.val),
    R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val U U.isOpen) →
    ∀ (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val),
      (∀ p, (E p).toLinearMap = TangentDifferential.differentialValue R S Subtype.val hi p) →
      ∀ (C : CotangentBundle S) (D : CotangentBundle R)
        (r : ℕ∞) (k : ℕ) (ω : Field R k),
        IsRegularField D r k ω → IsCompact (supportValue ω) →
        IsRegularField C r k (extendByZeroValue E ω)

def extension_continuousType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U : Opens M} {R : SmoothManifold n a U} (hi : IsSmoothMap R S Subtype.val),
    R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val U U.isOpen) →
    ∀ (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val),
      (∀ p, (E p).toLinearMap = TangentDifferential.differentialValue R S Subtype.val hi p) →
      ∀ (C : CotangentBundle S) (D : CotangentBundle R) (k : ℕ) (ω : Field R k),
        IsContinuousField D k ω → IsCompact (supportValue ω) →
        IsContinuousField C k (extendByZeroValue E ω)

def extension_derivativeType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {U : Opens M} {R : SmoothManifold n a U} (hi : IsSmoothMap R S Subtype.val),
    R.smoothStructure.val =
      maximalExtension (⊤ : ℕ∞) (openSubsetAtlas S.smoothStructure.val U U.isOpen) →
    ∀ (E : ∀ p : U, TangentSpace R p ≃ₗ[ℝ] TangentSpace S p.val),
      (∀ p, (E p).toLinearMap = TangentDifferential.differentialValue R S Subtype.val hi p) →
      ∀ (C : CotangentBundle S) (D : CotangentBundle R) (k : ℕ) (ω : Field R k),
        IsRegularField D 1 k ω → IsCompact (supportValue ω) →
        exteriorDerivativeValue C k (extendByZeroValue E ω) =
          extendByZeroValue E (exteriorDerivativeValue D k ω)

end Specs.Geo06.FormSupport
