import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.STube

/-! Hypotheses of Chapter 8, auxiliary lemma 2. -/
namespace JointTopology.TubeData
open SmoothManifolds ModelData
noncomputable section
universe u v w z t k

variable {n m : ℕ} {a b : ModelKind}
  {A : Type u} {M : Type v} [TopologicalSpace A] [TopologicalSpace M]

/-- A smooth map on an open part of the ambient manifold, with its own target. -/
structure LocalMap (T : Manifold m b M) where
  Target : Type w
  [topology : TopologicalSpace Target]
  dim : ℕ
  kind : ModelKind
  manifold : Manifold dim kind Target
  boundaryless : IsBoundaryless manifold
  domain : Set M
  isOpen : IsOpen domain
  map : domain → Target
  smooth : SmoothOnOpen T manifold domain map

attribute [instance] LocalMap.topology

variable {T : Manifold m b M}

/-- The factor is defined on an open set containing the image of the
whole common neighborhood (the domain of F). -/
def FactorsThrough (G : LocalMap.{v,w} T) (F : LocalMap.{v,z} T) : Prop :=
  ∃ (h : F.domain ⊆ G.domain) (V : Set F.Target), IsOpen V ∧
    ∃ (g : V → G.Target), SmoothOnOpen F.manifold G.manifold V g ∧
      ∀ x : F.domain, ∃ hx : F.map x ∈ V,
        G.map ⟨x.val, h x.property⟩ = g ⟨F.map x, hx⟩

/-- The restriction to the embedded center is submersive at s.
Only the germ at s of the representative on A matters. -/
def SubmersiveAlong (S : Manifold n a A) (i : A → M) (s : A)
    (F : LocalMap.{v,z} T) : Prop :=
  i s ∈ F.domain ∧ ∃ f : A → F.Target,
    (∀ x : A, ∀ hx : i x ∈ F.domain, f x = F.map ⟨i x,hx⟩) ∧
    MapClassData.IsSubmersionAt S F.manifold f s

/-- Input data only. The common submersion and its range manifold may
vary with the point, even for the empty family of constraints. -/
structure TubeProblem (S : Manifold n a A) (Y : Manifold m b M) (i : A → M)
    (J : Type k) where
  center : IsBoundaryless S
  ambient : IsBoundaryless Y
  embedded : IsSmoothEmbedding S Y i
  locallyClosed : IsLocallyClosed (Set.range i)
  H : LocalMap.{v,w} Y
  near : Set.range i ⊆ H.domain
  finite : Finite J
  C : J → Set M
  trace : ∀ j, closure (C j) ∩ Set.range i = C j ∩ Set.range i
  constraint : J → LocalMap.{v,t} Y
  definedOn : ∀ j, C j ∩ Set.range i ⊆ (constraint j).domain
  factorization : ∀ s : A, ∃ F : LocalMap.{v,z} Y,
    SubmersiveAlong S i s F ∧ FactorsThrough H F ∧
      ∀ j, i s ∈ C j → FactorsThrough (constraint j) F

end
end JointTopology.TubeData

namespace JointTopology.TubeContracts
noncomputable section
universe u v w z t k
def LocalMapType := type_of% (@TubeData.LocalMap.{v,w})
def LocalMapValue : LocalMapType.{v,w} := @TubeData.LocalMap.{v,w}
def FactorsThroughType := type_of% (@TubeData.FactorsThrough.{v,w,z})
def FactorsThroughValue : FactorsThroughType.{v,w,z} := @TubeData.FactorsThrough.{v,w,z}
def SubmersiveAlongType := type_of% (@TubeData.SubmersiveAlong.{u,v,z})
def SubmersiveAlongValue : SubmersiveAlongType.{u,v,z} := @TubeData.SubmersiveAlong.{u,v,z}
def TubeProblemType := type_of% (@TubeData.TubeProblem.{u,v,w,z,t,k})
def TubeProblemValue : TubeProblemType.{u,v,w,t,k} := @TubeData.TubeProblem.{u,v,w,z,t,k}
end
end JointTopology.TubeContracts
