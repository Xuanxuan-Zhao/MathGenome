import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DifferentialForms
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CotangentBundles

/-! Pullback in the original exterior cotangent fibers (GEO-06 C04.01). -/

set_option autoImplicit false
noncomputable section

namespace Specs.Geo06.FormPullback

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.CovectorData
  _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ExteriorData _root_.SmoothManifolds.ExteriorDerivativeData
  _root_.SmoothManifolds.FormPullbackData _root_.SmoothManifolds.FiniteRegularityData
open Specs.Geo06.FiniteRegularityTangent (IsSmoothFiberComparison)
open Set

universe u

abbrev pullback_applyType := Specs.SmoothManifolds.Ch07.FormPullback.pullback_applyType.{u}
abbrev pullback_zeroType := Specs.SmoothManifolds.Ch07.FormPullback.pullback_zeroType.{u}
abbrev pullback_idType := Specs.SmoothManifolds.Ch07.FormPullback.pullback_idType.{u}
abbrev pullback_compType := Specs.SmoothManifolds.Ch07.FormPullback.pullback_compType.{u}
abbrev pullback_wedgeType := Specs.SmoothManifolds.Ch07.FormPullback.pullback_wedgeType.{u}
abbrev signed_jacobianType := Specs.SmoothManifolds.Ch07.FormPullback.signed_jacobianType.{u}
abbrev pullback_smoothType := Specs.SmoothManifolds.Ch07.FormPullback.pullback_smoothType.{u}
abbrev pullback_regularType := Specs.SmoothManifolds.Ch07.ExteriorDerivative.pullback_regularType.{u}

section Maps

variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  (S : SmoothManifold n a M) (T : SmoothManifold m b N)

def smoothPullbackValue (f : M → N) (hf : IsSmoothMap S T f) {k : ℕ}
    (ω : Field T k) : Field S k :=
  pullbackField S T f (TangentDifferential.differentialValue S T f hf) ω

/-- Fiber comparisons with the canonical smooth tangent spaces. -/
structure TangentComparison (p : M) where
  fiber : FiberModel S.smoothStructure.val p
  equiv : letI := fiber.group; letI := fiber.module
    CoordinateTangent S.smoothStructure.val p ≃ₗ[ℝ] TangentSpace S p
  compatible : IsSmoothFiberComparison S p fiber equiv

def finiteDifferential (f : M → N) (p : M)
    (E : TangentComparison S p) (F : TangentComparison T (f p)) :
    TangentSpace S p →ₗ[ℝ] TangentSpace T (f p) :=
  CotangentBundles.finiteDifferentialValue T S f S.smoothStructure.property.1.1
    T.smoothStructure.property.1.1 p E.fiber F.fiber E.equiv F.equiv

def finitePullbackValue (f : M → N)
    (E : ∀ p, TangentComparison S p) (F : ∀ q, TangentComparison T q)
    {k : ℕ} (ω : Field T k) : Field S k :=
  pullbackField S T f (fun p => finiteDifferential S T f p (E p) (F (f p))) ω

end Maps

abbrev smoothPullbackType := type_of% @smoothPullbackValue
abbrev finitePullbackType := type_of% @finitePullbackValue

section Coefficients

variable {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}

/-- Rows are target tangent indices and columns are source tangent indices. -/
def jacobianMinor (k : ℕ) (J : Euclidean n →L[ℝ] Euclidean m)
    (I : Index n k) (K : Index m k) : ℝ :=
  (Matrix.of (fun i j : Fin k =>
    J (Pi.single (Set.powersetCard.ofFinEmbEquiv.symm I j) 1)
      (Set.powersetCard.ofFinEmbEquiv.symm K i))).det

end Coefficients

def pullback_coefficientsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : M → N)
    (L : ∀ p, TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
    (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
    (d : ModelChart m b N) (hd : d ∈ T.smoothStructure.val)
    (p : M) (hp : p ∈ c.source) (hq : f p ∈ d.source)
    (J : Euclidean n →L[ℝ] Euclidean m),
    (∀ v, D.tangent.fiberCoordinates.equiv d hd (f p) hq (L p v) =
      J (C.tangent.fiberCoordinates.equiv c hc p hp v)) →
    ∀ (k : ℕ) (ω : Field T k) (I : Index n k),
    coefficients C k c hc (pullbackField S T f L ω) ⟨p, hp⟩ I =
      ∑ K : Index m k, coefficients D k d hd ω ⟨f p, hq⟩ K * jacobianMinor k J I K

def pullback_continuous_smoothType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : M → N)
    (hf : IsSmoothMap S T f) (k : ℕ) (ω : Field T k),
    IsContinuousField D k ω → IsContinuousField C k (smoothPullbackValue S T f hf ω)

def pullback_continuousType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : M → N),
    ManifoldContDiff 1 S.smoothStructure.val T.smoothStructure.val f →
    ∀ (E : ∀ p, TangentComparison S p) (F : ∀ q, TangentComparison T q)
      (k : ℕ) (ω : Field T k),
    IsContinuousField D k ω → IsContinuousField C k (finitePullbackValue S T f E F ω)

/-- The signed multiplier also uses the actual chart derivative at finite regularity. -/
def signed_jacobian_finiteType : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold n b N)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : M → N),
    ManifoldContDiff 1 S.smoothStructure.val T.smoothStructure.val f →
    ∀ (E : ∀ p, TangentComparison S p) (F : ∀ q, TangentComparison T q)
      (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val)
      (d : ModelChart n b N) (hd : d ∈ T.smoothStructure.val)
      (p : M) (hp : p ∈ c.source) (hq : f p ∈ d.source) (ω : Field T n),
    topCoefficient C.tangent.fiberCoordinates c hc p hp (finitePullbackValue S T f E F ω) =
      topCoefficient D.tangent.fiberCoordinates d hd (f p) hq ω *
        (Matrix.of (fun i j => chartDerivative c d f p (Pi.single j 1) i)).det

/-- A continuous pullback exists on every given pair of smooth manifolds.
It is independent of the comparisons and specializes to the germ pullback. -/
def finite_pullback_existsType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (C : CotangentBundle S) (D : CotangentBundle T) (f : M → N),
    ManifoldContDiff 1 S.smoothStructure.val T.smoothStructure.val f →
    ∀ (k : ℕ) (ω : Field T k), IsContinuousField D k ω →
    ∃! η : Field S k, IsContinuousField C k η ∧
      (∀ (E : ∀ p, TangentComparison S p) (F : ∀ q, TangentComparison T q),
        η = finitePullbackValue S T f E F ω) ∧
      ∀ hf : IsSmoothMap S T f, η = smoothPullbackValue S T f hf ω

def pullback_oneType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold n a M) (T : SmoothManifold m b N)
    (f : M → N) (L : ∀ p, TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
    (ω : Field T 1) (p : M),
    exteriorPower.oneEquiv ℝ (CotangentFiber S p) (pullbackField S T f L ω p) =
      (ambientRestriction T f
        (fun q => exteriorPower.oneEquiv ℝ (CotangentFiber T q) (ω q)) p).comp (L p)

/-- Restriction along the actual inclusion, with the given topology on the
source. The intrinsic result is independent of all tangent comparisons. -/
def restriction_continuousType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {N : Type u} [TopologicalSpace N]
    {s : Set N} {t : TopologicalSpace s}
    (S : @SmoothManifold n a s t) (T : SmoothManifold m b N)
    (C : CotangentBundle S) (D : CotangentBundle T),
    letI : TopologicalSpace s := t
    (ManifoldMapClasses.IsContDiffImmersedInclusionValue
      S.smoothStructure.val T.smoothStructure.val 1 ∨
      ManifoldMapClasses.IsContDiffEmbeddedInclusionValue
      S.smoothStructure.val T.smoothStructure.val 1) →
    ∀ (k : ℕ) (ω : Field T k), IsContinuousField D k ω →
    ∃! η : Field S k, IsContinuousField C k η ∧
      (∀ (E : ∀ p, TangentComparison S p) (F : ∀ q, TangentComparison T q),
        η = finitePullbackValue S T Subtype.val E F ω) ∧
      ∀ hi : IsSmoothMap S T Subtype.val,
        η = smoothPullbackValue S T Subtype.val hi ω

/-- A smooth immersed or embedded inclusion uses the germ differential and
preserves local ambient coefficient regularity, in particular orders 1 and ∞. -/
def restriction_regularType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {N : Type u} [TopologicalSpace N]
    {s : Set N} {t : TopologicalSpace s}
    (S : @SmoothManifold n a s t) (T : SmoothManifold m b N)
    (C : CotangentBundle S) (D : CotangentBundle T),
    letI : TopologicalSpace s := t
    (ManifoldMapClasses.IsSmoothlyImmersedInclusionValue S T ∨
      ManifoldMapClasses.IsSmoothlyEmbeddedInclusionValue S T) →
    ∃ hi : IsSmoothMap S T Subtype.val,
      ∀ (k : ℕ) (ω : Field T k),
        (∀ r : ℕ∞, IsRegularField D r k ω →
          IsRegularField C r k (smoothPullbackValue S T Subtype.val hi ω)) ∧
        (IsContinuousField D k ω →
          IsContinuousField C k (smoothPullbackValue S T Subtype.val hi ω)) ∧
        (∀ (B : FormBundle D k) (A : FormBundle C k), IsForm B ω →
          IsForm A (smoothPullbackValue S T Subtype.val hi ω))

end Specs.Geo06.FormPullback
