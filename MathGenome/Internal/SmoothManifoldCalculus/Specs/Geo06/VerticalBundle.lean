import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.CotangentBundles
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.RegularLevelSubmanifolds

/-! The vertical tangent bundle and the two exact sequences of GEO-06 D02.02. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false

namespace Specs.Geo06.VerticalBundle

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.CovectorData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.MapClassData
open Specs.Geo06.TangentDifferential (differentialValue)
open Specs.Geo06.CotangentBundles (PulledCotangent dualDifferentialValue)
open Specs.Geo06.RegularLevelSubmanifolds (fiber)
open Bundle

universe u

section

variable {m n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  (S : SmoothManifold m a M) (T : SmoothManifold n b N)
  (p : M → N) (hp : IsSmoothMap S T p)

/-- The actual kernel of the full tangent differential, including at the boundary. -/
def verticalSpace (x : M) : Submodule ℝ (TangentSpace S x) :=
  LinearMap.ker (differentialValue S T p hp x)

abbrev verticalSpaceType := type_of% @verticalSpace
def verticalSpaceValue : verticalSpaceType.{u} := @verticalSpace

instance verticalAddCommGroup (x : M) : AddCommGroup ↥(verticalSpace S T p hp x) :=
  @Submodule.addCommGroup ℝ (TangentSpace S x) _ inferInstance inferInstance
    (verticalSpace S T p hp x)

instance verticalModule (x : M) : Module ℝ ↥(verticalSpace S T p hp x) :=
  @Submodule.module ℝ (TangentSpace S x) _ inferInstance inferInstance
    (verticalSpace S T p hp x)

/-- The same kernel construction applies to a source with ordinary boundary.
Its inclusion and differential are the canonical smooth arrows over the source. -/
structure VerticalTangentBundle where
  source : CotangentBundle S
  target : CotangentBundle T
  pullback : letI := target.realization.space.topology
    PullbackBundle target.realization.space.bundle S p
  space : @BundleSpace m a M _ S (m - n) M (fun x => ↥(verticalSpace S T p hp x))
    (fun _ => inferInstance) (fun _ => inferInstance)
  kernel_smooth : letI := source.realization.space.topology
    IsSmoothSubbundle source.realization.space.bundle (m - n) (verticalSpace S T p hp)
  inclusion : letI := space.topology
    letI := source.realization.space.topology
    SmoothBundleMorphism space.bundle source.realization.space.bundle
  differential : letI := target.realization.space.topology
    letI := source.realization.space.topology
    letI := pullback.space.topology
    SmoothBundleMorphism source.realization.space.bundle pullback.space.bundle
  inclusion_eq : letI := space.topology; letI := source.realization.space.topology
    ∀ x, inclusion.linearMap x = (verticalSpace S T p hp x).subtype
  differential_eq : letI := target.realization.space.topology
    letI := source.realization.space.topology
    letI := pullback.space.topology
    ∀ x, differential.linearMap x = differentialValue S T p hp x
  exact : letI := target.realization.space.topology
    letI := space.topology; letI := source.realization.space.topology
    letI := pullback.space.topology
    ∀ x, Function.Injective (inclusion.linearMap x) ∧
    LinearMap.range (inclusion.linearMap x) = LinearMap.ker (differential.linearMap x) ∧
    Function.Surjective (differential.linearMap x)

/-- The dual sequence uses the actual pulled-back cotangent bundle and actual
dual of the kernel, with precomposition and restriction as its two arrows. -/
structure VerticalDualSequence (V : VerticalTangentBundle S T p hp) where
  pullback : PulledCotangent T S V.target p
  dual : letI := V.space.topology
    DualBundle V.space.bundle
  pull : letI := (cotangentSpace V.target).topology
    letI := pullback.space.topology
    letI := (cotangentSpace V.source).topology
    SmoothBundleMorphism pullback.space.bundle (cotangentSpace V.source).bundle
  restrict : letI := V.space.topology
    letI := (cotangentSpace V.source).topology
    letI := dual.space.topology
    SmoothBundleMorphism (cotangentSpace V.source).bundle dual.space.bundle
  pull_eq : letI := (cotangentSpace V.target).topology
    letI := pullback.space.topology; letI := (cotangentSpace V.source).topology
    ∀ x, pull.linearMap x = dualDifferentialValue T S p hp x
  restrict_eq : letI := V.space.topology
    letI := (cotangentSpace V.source).topology; letI := dual.space.topology
    ∀ x, restrict.linearMap x = (verticalSpace S T p hp x).subtype.dualMap
  exact : letI := V.space.topology
    letI := (cotangentSpace V.target).topology
    letI := pullback.space.topology; letI := (cotangentSpace V.source).topology
    letI := dual.space.topology
    ∀ x, Function.Injective (pull.linearMap x) ∧
    LinearMap.range (pull.linearMap x) = LinearMap.ker (restrict.linearMap x) ∧
    Function.Surjective (restrict.linearMap x)

/-- Under the differential of the inclusion, the tangent bundle of a fiber
is smoothly isomorphic to the pullback of the same vertical bundle. -/
structure FiberTangentIdentification (V : VerticalTangentBundle S T p hp) (y : N)
    (R : SmoothManifold (m - n) a (fiber p y)) where
  tangent : SmoothManifolds.TangentBundleData.TangentBundleStructure R
  realization : TangentRealization tangent
  pullback : letI := V.space.topology
    PullbackBundle V.space.bundle R Subtype.val
  inclusion_smooth : IsSmoothMap R S Subtype.val
  equiv : ∀ x : fiber p y, TangentSpace R x ≃ₗ[ℝ] verticalSpace S T p hp x.val
  equiv_eq : ∀ x v, (equiv x v).val = differentialValue R S Subtype.val inclusion_smooth x v
  smooth : letI := V.space.topology
    letI := pullback.space.topology
    letI := realization.space.topology
    IsSmoothMap realization.space.bundle.totalManifold pullback.space.bundle.totalManifold
      (fun q => ⟨q.proj, equiv q.proj q.snd⟩)
  inverse_smooth : letI := V.space.topology
    letI := pullback.space.topology
    letI := realization.space.topology
    IsSmoothMap pullback.space.bundle.totalManifold realization.space.bundle.totalManifold
      (fun q => ⟨q.proj, (equiv q.proj).symm q.snd⟩)

end

def exists_verticalBundleType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : M → N),
    intrinsicBoundary T = ∅ →
    ∀ hp : IsSmoothMap S T p, IsSubmersion S T p → Nonempty (VerticalTangentBundle S T p hp)

def exists_dualSequenceType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : M → N)
    (hp : IsSmoothMap S T p) (V : VerticalTangentBundle S T p hp),
    Nonempty (VerticalDualSequence S T p hp V)

def fiber_tangentType : Prop :=
  ∀ {m n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (S : SmoothManifold m a M) (T : SmoothManifold n b N) (p : M → N)
    (hp : IsSmoothMap S T p) (V : VerticalTangentBundle S T p hp),
    intrinsicBoundary S = ∅ → intrinsicBoundary T = ∅ →
    ∀ y : N, (fiber p y).Nonempty →
      IsClosed (fiber p y) ∧
      ∃ R : SmoothManifold (m - n) a (fiber p y),
        intrinsicBoundary R = ∅ ∧ IsSmoothEmbedding R S Subtype.val ∧
        Nonempty (FiberTangentIdentification S T p hp V y R)

end Specs.Geo06.VerticalBundle
