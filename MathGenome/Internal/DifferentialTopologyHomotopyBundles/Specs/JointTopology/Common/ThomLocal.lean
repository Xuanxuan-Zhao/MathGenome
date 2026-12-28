import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Thom
import Mathlib.Algebra.Field.ZMod

noncomputable section
open CategoryTheory P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
  P202Specs.ThomClass SmoothManifolds.AtlasData SmoothManifolds.MapClassData
  SmoothManifolds.BundleOperationsData SmoothManifolds.AbstractTubularData
attribute [local instance] normalTopology
set_option backward.isDefEq.respectTransparency false
namespace JointTopology.ThomLocalSpec
universe u v
variable {m n : ℕ} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
  {T : SmoothManifold m .euclidean P} {S : SmoothManifold n .euclidean M} {i : P → M}

/-- Local choices of positive cohomology generators with agreement on overlaps.
Over the integers the two choices encode the two signs, also in degree zero. -/
structure ChartData (R : Type v) [CommRing R] (N : NormalBundle T S i) (d : ℕ) where
  a : P → P
  U : P → Set P
  opened : ∀ p, IsOpen (U p)
  mem : ∀ p, p ∈ U p
  sub : ∀ p, U p ⊆ (normalBundle N).baseSet (a p)
  g : P → relativeCohomology R R (modelPair.{u} (n-m)) d
  generates : ∀ p, Function.Bijective (fun r : R => r • g p)
  agree : ∀ p q x (h : x ∈ U p) (k : x ∈ U q),
    (relativeCohomologyFunctor R R d).map (fiberCoordinates N (a p) x (sub p h)).op (g p) =
    (relativeCohomologyFunctor R R d).map (fiberCoordinates N (a q) x (sub q k)).op (g q)

def assembleType : Prop :=
  ∀ (R : Type v) [CommRing R] {m n d : ℕ} {P M : Type u} [TopologicalSpace P]
    [TopologicalSpace M] {T : SmoothManifold m .euclidean P} {S : SmoothManifold n .euclidean M}
    {i : P → M} (N : NormalBundle T S i) (D : ChartData R N d),
    ∃ o : Orientation R N d, ∀ p x (h : x ∈ D.U p),
      (relativeCohomologyFunctor R R d).map
        (fiberCoordinates N (D.a p) x (D.sub p h)).op (D.g p) = o.generator x

def modTwoType : Prop :=
  ∀ {m n d : ℕ} {P M : Type u} [TopologicalSpace P] [TopologicalSpace M]
    {T : SmoothManifold m .euclidean P} {S : SmoothManifold n .euclidean M}
    {i : P → M} (N : NormalBundle T S i), (∀ _ : P, d = n-m) →
    ∃! o : Orientation (ZMod 2) N d, True

def diskType : Prop :=
  ∀ (R : Type v) [CommRing R] {m n d : ℕ} {P M : Type u} [TopologicalSpace P]
    [TopologicalSpace M] {T : SmoothManifold m .euclidean P} {S : SmoothManifold n .euclidean M}
    {i : P → M} (N : NormalBundle T S i) (o : Orientation R N d)
    (c : relativeCohomology R R (ambientPair i) d),
    HasFiberValues R o c ↔ ThomSpec.embedded R N o c

def normalizedType : Prop :=
  ∀ (R : Type v) [CommRing R] {m n d : ℕ} {P M : Type u} [TopologicalSpace P]
    [TopologicalSpace M] [CompactSpace P] {T : SmoothManifold m .euclidean P}
    {S : SmoothManifold n .euclidean M} {i : P → M}, IsSmoothEmbedding T S i →
    ∀ (N : NormalBundle T S i), (∀ _ : P, d = n-m) → ∀ o : Orientation R N d,
    (∃ K : TubularNeighborhood N, NormalCompatible N K) ∧
    ∃! c : relativeCohomology R R (ambientPair i) d, ThomSpec.embedded R N o c

def prodPair (X : TopCat.{u}) (B : Pair.{u}) : Pair.{u} :=
  ⟨TopCat.of (X × B.space), {z | z.2 ∈ B.subspace}⟩
def proj (X : TopCat.{u}) (B : Pair.{u}) : prodPair X B ⟶ B where
  map := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  mapsTo := fun _ h => h
def sectionAt (X : TopCat.{u}) (B : Pair.{u}) (x : X) : B ⟶ prodPair X B where
  map := TopCat.ofHom ⟨fun b => (x,b), continuous_const.prodMk continuous_id⟩
  mapsTo := fun _ h => h

/-- B can be any restricted normal coordinate pair. Only the central slice of
the product parametrization needs to agree with the normal chart. -/
def productType : Prop :=
  ∀ (R : Type v) [CommRing R] {m n d : ℕ} {P M : Type u} [TopologicalSpace P]
    [TopologicalSpace M] {T : SmoothManifold m .euclidean P} {S : SmoothManifold n .euclidean M}
    {i : P → M} (N : NormalBundle T S i) (o : Orientation R N d)
    (c : relativeCohomology R R (ambientPair i) d), ThomSpec.embedded R N o c →
    ∀ (K : TubularNeighborhood N), NormalCompatible N K →
    ∀ (a p : P) (hp : p ∈ (normalBundle N).baseSet a)
      (g : relativeCohomology R R (modelPair.{u} (n-m)) d),
    (relativeCohomologyFunctor R R d).map (fiberCoordinates N a p hp).op g = o.generator p →
    ∀ (X : TopCat.{u}) (x : X), ContinuousMap.Homotopic (ContinuousMap.id X)
      (ContinuousMap.const X x) →
    ∀ (B : Pair.{u}) (j : B ⟶ slicePair N K p) (f : prodPair X B ⟶ ambientPair i),
    sectionAt X B x ≫ f = j ≫ sliceToAmbient N K p →
    (relativeCohomologyFunctor R R d).map f.op c =
      (relativeCohomologyFunctor R R d).map
        (proj X B ≫ j ≫ sliceToFiber N K p ≫ fiberCoordinates N a p hp).op g
end JointTopology.ThomLocalSpec
