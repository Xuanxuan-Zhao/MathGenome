import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BInduced

namespace JointTopology.Bundles.Curvature
open SmoothManifolds ModelData FormData Specs.Geo0702.Core.Principal
noncomputable section
universe u
local notation "TS" => TangentData.TangentSpace

def eval₂ {n d : ℕ} {M G : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    (A : LieForm S L 2) (x : M) (v w : TS S x) : PrincipalLieAlgebra L :=
  (principalLieCoordinates L).symm (fun i => ExteriorData.evaluate _ 2 ((A i).val x) ![v,w])

def bianchiType : Prop :=
  ∀ {n d : ℕ} {M G : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    (H : LieStructure L) (A : LieForm S L 1),
    covariantDerivative H A (localCurvature H A) = 0

def tensorialType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P) (ω : PrincipalConnection B),
    let Ω := eval₂ (L := L) (principalCurvature B ω)
    (∀ p v w, v ∈ BMaurer.vertical B p ∨ w ∈ BMaurer.vertical B p → Ω p v w = 0) ∧
    ∀ p g v w, Ω (B.action.act p g) (principalRightDifferential B g p v)
      (principalRightDifferential B g p w) = principalAdjoint H g⁻¹ (Ω p v w)

/-- Adjoint bundle presentation by all local representatives and their transition law.
The two smooth maps into the section domains parametrize the overlap. -/
def localType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P) (ω : PrincipalConnection B)
    {U : Set M} {hu : IsOpen U} (s : LocalSection B U hu),
    localCurvature H (localForm B ω s) = vectorPullback s.toFun s.smooth (principalCurvature B ω) ∧
    ∀ {V : Set M} {hv : IsOpen V} (t : LocalSection B V hv)
      {m : ℕ} {N : Type u} [TopologicalSpace N] (T : Manifold m .euclidean N)
      (a : N → U) (b : N → V) (g : N → G)
      (ha : IsSmooth T (openManifold S U hu) a) (hb : IsSmooth T (openManifold S V hv) b)
      (hg : IsSmooth T L g),
      (∀ x, t.toFun (b x) = B.action.act (s.toFun (a x)) (g x)) →
      ∀ x v w, eval₂ (L := L) (vectorPullback b hb (localCurvature H (localForm B ω t))) x v w =
        principalAdjoint H (g x)⁻¹
          (eval₂ (L := L) (vectorPullback a ha (localCurvature H (localForm B ω s))) x v w)

def pullType : Prop :=
  ∀ {n d : ℕ} {M G P : Type u} [TopologicalSpace M] [TopologicalSpace G] [Group G]
    [TopologicalSpace P] {S : Manifold n .euclidean M} {L : Manifold d .euclidean G}
    {H : LieStructure L} (B : SmoothPrincipalBundle S L H P)
    {m : ℕ} {N Q : Type u} [TopologicalSpace N] [TopologicalSpace Q]
    {T : Manifold m .euclidean N} (D : SmoothPrincipalBundle T L H Q)
    (f : Q → P) (hf : IsSmooth D.totalManifold B.totalManifold f),
    (∀ q g, f (D.action.act q g) = B.action.act (f q) g) →
    ∀ ω : PrincipalConnection B, ∃ η : PrincipalConnection D,
      η.form = vectorPullback f hf ω.form ∧
      principalCurvature D η = vectorPullback f hf (principalCurvature B ω)

def inducedType : Prop := Induced.curvatureType.{u} ∧ Induced.squareType.{u}
end
end JointTopology.Bundles.Curvature
