import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DThomCap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.OrdinaryDuality
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Homology

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open P202Specs.LocalOrientation P202Specs.CompactOrientation P202Specs.CupProduct
open P202Specs.RelativeCupProduct P202Specs.CapProducts
namespace JointTopology.SubmanifoldDual
universe u
variable (R : Type u) [CommRing R]

/-- The ambient duality isomorphism with the front-face cap convention. -/
def ByCap (Y : Type) [TopologicalSpace Y] (n : ℕ)
    (G : homology R R (TopCat.of Y) n)
    (D : ∀ p : ℤ, ordinaryCohomology R R (TopCat.of Y) p ≃ₗ[R]
        homology R R (TopCat.of Y) ((n : ℤ)-p)) : Prop :=
  ∀ (p : ℕ) (a : (ordinaryCochains R R (TopCat.of Y)).cycles (p : ℤ))
    (z : (ordinaryComplex R R (TopCat.of Y)).cycles (n : ℤ)),
    (ordinaryComplex R R (TopCat.of Y)).homologyπ _ z = G →
    ∃ c : (ordinaryComplex R R (TopCat.of Y)).cycles ((n : ℤ)-p),
      (ordinaryComplex R R (TopCat.of Y)).iCycles _ c =
        P202Specs.CapProducts.cap R (TopCat.of Y) p n (cocycleValue R (TopCat.of Y) p a)
          ((ordinaryComplex R R (TopCat.of Y)).iCycles _ z) ∧
      D p ((ordinaryCochains R R (TopCat.of Y)).homologyπ _ a) =
        (ordinaryComplex R R (TopCat.of Y)).homologyπ _ c

/-- Local definition of the normal-first Thom class. Off a closed set Z
disjoint from the image, take a tube projection and contraction. Test on
normal slices against generators whose ordered product with the base
generator gives the excised ambient orientation at each point. -/
def NormalThom {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    (i : TopCat.of S ⟶ TopCat.of Y) (r k : ℕ) (o : LocalChoice R k S)
    (G : homology R R (TopCat.of Y) ((r+k : ℕ) : ℤ))
    (a : HR R (supportedPair Y (Set.range i)) r) : Prop :=
  ∃ (Z : Set Y) (hz : IsClosed Z) (hs : Z ⊆ (Set.range i)ᶜ)
    (hc : IsClosed (Set.range i)),
    let E : P202Specs.Excision.Data := ⟨supportedPair Y (Set.range i),Z,hs,
      by change closure Z ⊆ interior (Set.range i)ᶜ
         rw [hz.closure_eq,hc.isOpen_compl.interior_eq]
         exact hs⟩
    ∃ π : E.excised.space ⟶ TopCat.of S,
      (∀ s : S, π ⟨i s,fun h => hs h ⟨s,rfl⟩⟩ = s) ∧
      Nonempty (TopCat.Homotopy E.inclusion.map (π ≫ i)) ∧
      ∀ μ : ThomCap.Hrel R E.excised (r+k),
        homologyMap (relativeMap (ordinaryFunctor R R) E.inclusion) ((r+k : ℕ) : ℤ) μ =
          homologyMap (projection (ordinaryFunctor R R) E.pair) ((r+k : ℕ) : ℤ) G →
        ThomCap.NormalFirst R (E.inclusion.map ⁻¹' Set.range i) π r k o
          (relativePullback R E.inclusion r a) μ

def dualType : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r k : ℕ) (S Y : Type) [TopologicalSpace S] [TopologicalSpace Y]
    [CompactSpace S] [CompactSpace Y]
    (M : P202Specs.LocalOrientation.Manifold k S)
    (N : P202Specs.LocalOrientation.Manifold (r+k) Y)
    (o : P202Specs.LocalOrientation.Orientation R M)
    (t : P202Specs.LocalOrientation.Orientation R N)
    (i : TopCat.of S ⟶ TopCat.of Y), Topology.IsEmbedding i →
    ∀ (F : homology R R (TopCat.of S) k)
      (G : homology R R (TopCat.of Y) ((r+k : ℕ) : ℤ)),
    HasLocalValues R o.val Set.univ (absoluteToSupported R S k F) →
    HasLocalValues R t.val Set.univ (absoluteToSupported R Y (r+k) G) →
    ∀ a : HR R (supportedPair Y (Set.range i)) r, NormalThom R i r k o.val G a →
    ∃ D : ∀ p : ℤ, ordinaryCohomology R R (TopCat.of Y) p ≃ₗ[R]
        homology R R (TopCat.of Y) (((r+k : ℕ) : ℤ)-p),
      ByCap R Y (r+k) G D ∧
      DCupSpec.shiftH R _ (by omega : ((r+k : ℕ) : ℤ)-r=(k : ℤ))
        (D r (forget R (supportedPair Y (Set.range i)) r a)) =
          (homologyFunctor R R (k : ℤ)).map i F

open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
  SmoothManifolds.AbstractTubularData P202Specs.ThomClass ThomCap
attribute [local instance] normalTopology

def smoothType : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (r k : ℕ) (S Y : Type) [TopologicalSpace S] [TopologicalSpace Y]
    [CompactSpace S] [CompactSpace Y] (T : SmoothManifold k .euclidean S)
    (U : SmoothManifold (r+k) .euclidean Y) (i : S → Y),
    ∀ hi : SmoothManifolds.MapClassData.IsSmoothEmbedding T U i,
    ∀ (N : NormalBundle T U i) (K : TubularNeighborhood N), NormalCompatible N K →
    ∀ (o : P202Specs.LocalOrientation.Orientation R (forgetSmooth T))
      (O : P202Specs.LocalOrientation.Orientation R (forgetSmooth U))
      (ν : P202Specs.ThomClass.Orientation R N r), normalSigns R N K o.val O.val ν →
    ∀ (F : homology R R (TopCat.of S) k) (G : homology R R (TopCat.of Y) ((r+k : ℕ) : ℤ)),
    HasLocalValues R o.val Set.univ (absoluteToSupported R S k F) →
    HasLocalValues R O.val Set.univ (absoluteToSupported R Y (r+k) G) →
    ∀ (u : HR R (ambientPair i) r), ThomSpec.embedded R N ν u →
    ∃ D : ∀ p : ℤ, ordinaryCohomology R R (TopCat.of Y) p ≃ₗ[R]
        homology R R (TopCat.of Y) (((r+k : ℕ) : ℤ)-p),
      ByCap R Y (r+k) G D ∧
      DCupSpec.shiftH R _ (by omega : ((r+k : ℕ) : ℤ)-r=(k : ℤ))
        (D r (forget R (ambientPair i) r u)) =
          (homologyFunctor R R (k : ℤ)).map
            (TopCat.ofHom ⟨i, continuous_iff_continuousAt.mpr
              (show ∀ p, ContinuousAt i p from fun p => (hi.1 p).1)⟩) F

def integralType : Prop :=
  let R := ℤ
  ∀ (r k : ℕ) (S Y : Type) [TopologicalSpace S] [TopologicalSpace Y]
    [CompactSpace S] [CompactSpace Y] (T : SmoothManifold k .euclidean S)
    (U : SmoothManifold (r+k) .euclidean Y) (i : S → Y),
    SmoothManifolds.MapClassData.IsSmoothEmbedding T U i →
    ∀ (N : NormalBundle T U i) (K : TubularNeighborhood N), NormalCompatible N K →
    ∀ (o : P202Specs.LocalOrientation.Orientation R (forgetSmooth T))
      (O : P202Specs.LocalOrientation.Orientation R (forgetSmooth U)),
    ∃ ν : P202Specs.ThomClass.Orientation R N r, normalSigns R N K o.val O.val ν

def modTwoType : Prop :=
  let R := (ZMod 2)
  ∀ (r k : ℕ) (S Y : Type) [TopologicalSpace S] [TopologicalSpace Y]
    [CompactSpace S] [CompactSpace Y] (T : SmoothManifold k .euclidean S)
    (U : SmoothManifold (r+k) .euclidean Y) (i : S → Y),
    SmoothManifolds.MapClassData.IsSmoothEmbedding T U i →
    ∀ (N : NormalBundle T U i) (K : TubularNeighborhood N), NormalCompatible N K →
    ∀ (o : P202Specs.LocalOrientation.Orientation R (forgetSmooth T))
      (O : P202Specs.LocalOrientation.Orientation R (forgetSmooth U)),
    ∃ ν : P202Specs.ThomClass.Orientation R N r, normalSigns R N K o.val O.val ν

end JointTopology.SubmanifoldDual
