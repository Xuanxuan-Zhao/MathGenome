import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleSections
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.ConstantRankBundles
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.QuotientBundles

/-! Independent contracts for the kernel and image assertions of GEO-06 C02.06(c). -/

namespace Specs.Geo06.ConstantRankBundleMorphisms

open _root_.SmoothManifolds _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.ConstantRankData _root_.SmoothManifolds.QuotientData Bundle

universe u v w z t

/-- A fiberwise linear map over the identity with a smooth total-space map. -/
abbrev SmoothBundleMorphismType :=
  Specs.SmoothManifolds.Ch05.ConstantRankBundles.SmoothBundleMorphismType.{u,v,w,z,t}

def SmoothBundleMorphismValue : SmoothBundleMorphismType.{u,v,w,z,t} :=
  @ConstantRankData.SmoothBundleMorphism

/-- The submodule is the span of the first k vectors in a smooth ambient
frame on a neighborhood of each base point. -/
abbrev IsSmoothSubbundleType :=
  Specs.SmoothManifolds.Ch05.ConstantRankBundles.IsSmoothSubbundleType.{u,v,w}

def IsSmoothSubbundleValue : IsSmoothSubbundleType.{u,v,w} :=
  @ConstantRankData.IsSmoothSubbundle

/-- The adapted ambient-frame condition is equivalent to having local bases
of the given submodules whose vectors are smooth as ambient sections. -/
def isSmoothSubbundle_iff_localBasisType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundle S r ι E) (k : ℕ) (K : (p : M) → Submodule ℝ (E p)),
    IsSmoothSubbundle B k K ↔ QuotientData.SmoothSubbundle B K k

/-- The actual fiberwise kernel and image of a constant-rank smooth morphism
are smooth subbundles of ranks r − k and k. -/
abbrev kernel_image_subbundlesType :=
  Specs.SmoothManifolds.Ch05.ConstantRankBundles.kernel_image_subbundlesType.{u,v,w,z,t}

end Specs.Geo06.ConstantRankBundleMorphisms
