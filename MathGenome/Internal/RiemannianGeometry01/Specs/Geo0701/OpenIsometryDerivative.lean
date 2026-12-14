import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenIsometry

set_option autoImplicit false

namespace Geo0701.Specs.OpenIsometryDerivative

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.DifferentialData
open P202.Geometry.KillingHopf.Transport
open Filter
open scoped Topology

universe u v w

def crossDifferentialAt_existsUniqueType : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N},
  ∀ (f : M → N) (p : M),
    ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p →
    ∃! L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p), CrossDifferential S T f p L

def crossDifferentialAt_jacobianType : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N},
  ∀ (f : M → N) (p : M),
    ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p →
    ∀ (L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p)),
      CrossDifferential S T f p L →
    ∀ (e : ModelChart n .euclidean M) (d : ModelChart m .euclidean N),
      e ∈ S.smoothStructure.val → d ∈ T.smoothStructure.val →
      p ∈ e.source → f p ∈ d.source →
    ∀ (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
      (F : TangentSpace T (f p) ≃ₗ[ℝ] Euclidean m),
      IsChartCoordinates S p e E → IsChartCoordinates T (f p) d F →
    ∀ (V : Set (Euclidean n)) (H : Euclidean n → Euclidean m),
      IsOpen V → (e p).val ∈ V → ContDiffOn ℝ (⊤ : ℕ∞) H V →
      (fun y => H (e y).val) =ᶠ[𝓝 p] (fun y => (d (f y)).val) →
    ∀ v, F (L v) = fderiv ℝ H (e p).val (E v)

def crossDifferentialAt_compType : Prop :=
  ∀ {n m l : ℕ} {M : Type u} {N : Type v} {Q : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace Q]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {U : SmoothManifold l .euclidean Q},
  ∀ (f : M → N) (g : N → Q) (p : M),
    ManifoldSmoothAt T.smoothStructure.val U.smoothStructure.val g (f p) →
    ∀ (L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
      (K : TangentSpace T (f p) →ₗ[ℝ] TangentSpace U (g (f p))),
      CrossDifferential S T f p L → CrossDifferential T U g (f p) K →
      CrossDifferential S U (g ∘ f) p (K.comp L)

def crossDifferentialAt_inverseType : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N},
  ∀ (f : M → N) (j : N → M) (p : M),
    ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p →
    ManifoldSmoothAt T.smoothStructure.val S.smoothStructure.val j (f p) →
    ∀ (hleft : j ∘ f =ᶠ[𝓝 p] id),
      f ∘ j =ᶠ[𝓝 (f p)] id →
    ∀ (L : TangentSpace S p →ₗ[ℝ] TangentSpace T (f p))
      (K : TangentSpace T (f p) →ₗ[ℝ] TangentSpace S (j (f p))),
      CrossDifferential S T f p L → CrossDifferential T S j (f p) K →
      (∀ v, cast (congrArg (TangentSpace S) hleft.eq_of_nhds) (K (L v)) = v) ∧
      (∀ v, L (cast (congrArg (TangentSpace S) hleft.eq_of_nhds) (K v)) = v)

-- Specializes to paired normal charts, including at their centers.
def crossDifferentialAt_linearInverseChartsType : Prop :=
  ∀ {n m : ℕ} {M : Type u} {N : Type v}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N},
  ∀ (f : M → N) (j : N → M) (p : M) (q : N) (hf : f p = q) (hj : j q = p),
    ∀ (e : ModelChart n .euclidean M) (d : ModelChart m .euclidean N),
      e ∈ S.smoothStructure.val → d ∈ T.smoothStructure.val →
      p ∈ e.source → q ∈ d.source →
    ∀ (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n)
      (F : TangentSpace T q ≃ₗ[ℝ] Euclidean m),
      IsChartCoordinates S p e E → IsChartCoordinates T q d F →
    ∀ A : Euclidean n ≃ₗ[ℝ] Euclidean m,
      (∀ᶠ y in 𝓝 p, f y ∈ d.source ∧ A (e y).val = (d (f y)).val) →
      (∀ᶠ z in 𝓝 q, j z ∈ e.source ∧ A.symm (d z).val = (e (j z)).val) →
      ManifoldSmoothAt S.smoothStructure.val T.smoothStructure.val f p ∧
      ManifoldSmoothAt T.smoothStructure.val S.smoothStructure.val j q ∧
      let B := (E.trans A).trans F.symm
      CrossDifferential S T f p
        (cast (congrArg (fun z => TangentSpace S p →ₗ[ℝ] TangentSpace T z) hf.symm)
          B.toLinearMap) ∧
      CrossDifferential T S j q
        (cast (congrArg (fun y => TangentSpace T q →ₗ[ℝ] TangentSpace S y) hj.symm)
          B.symm.toLinearMap)

end Geo0701.Specs.OpenIsometryDerivative
