import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.EilenbergZilber
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.PrismHomotopy
import Mathlib.Algebra.Homology.QuasiIso

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.AlexanderWhitney P202Specs.ShuffleModel P202Specs.EilenbergZilber
open P202Specs.RelativeCupProduct
namespace JointTopology.EZSpec
universe u w

abbrev naturalComparison_type := P202Specs.EilenbergZilber.naturalComparison_type.{u,w}
abbrev naturalHomotopies_type := P202Specs.EilenbergZilber.naturalHomotopies_type.{u,w}
abbrev equivalence_type := P202Specs.EilenbergZilber.equivalence_type.{u,w}
abbrev relativeCompatibility_type := P202Specs.EilenbergZilber.relativeCompatibility_type.{u,w}

/-- The differential in tensorComplex uses the left degree in its Koszul sign. -/
def tensorSign_type : Prop := ∀ (R : Type u) [CommRing R] (X Y : TopCat.{w})
    (n : ℕ) (z : Total R X Y (n+1)) (i : Diagonal n),
  ((tensorComplex R X Y).d (n+1) n z : Total R X Y n) i =
    leftBoundary R X Y i.val.1 i.val.2
      (z ⟨(i.val.1+1,i.val.2), by have := i.property; omega⟩) +
    (-1 : ℤ)^i.val.1 • rightBoundary R X Y i.val.1 i.val.2
      (z ⟨(i.val.1,i.val.2+1), by have := i.property; omega⟩)

def sides (X Y : TopCat.{w}) (A : Set X) (B : Set Y) : TwoSubspaces.{w} :=
  ⟨productSpace X Y, {z | z.1 ∈ A}, {z | z.2 ∈ B}⟩

/-- Identify the sum killed by the integer-indexed quotient after the
ordinary degree identification. -/
def productRange_type : Prop := ∀ (R : Type u) [CommRing R] (X Y : TopCat.{w})
    (A : Set X) (B : Set Y) (n : ℕ),
  (((sumInclusion R (sides X Y A B)).f (n : ℤ)) ≫
    (ordinaryNonnegativeIso R R (productSpace X Y) n).hom).hom.range =
      productPair R X Y A B n

/-- Quotients specified by surjections with their exact kernels. -/
def relativeEquivalence_type : Prop := ∀ (R : Type u) [CommRing R] (X Y : TopCat.{w})
    (A : Set X) (B : Set Y),
  ∃ (C D : ChainComplex (ModuleCat.{max u w} R) ℕ)
    (p : complex R R (productSpace X Y) ⟶ C) (q : tensorComplex R X Y ⟶ D)
    (e : HomotopyEquiv C D), Epi p ∧ Epi q ∧
    ∀ n, (p.f n).hom.ker = productPair R X Y A B n ∧
      (q.f n).hom.ker = tensorPair R X Y A B n ∧
      p.f n ≫ e.hom.f n = ModuleCat.ofHom (aw R X Y n) ≫ q.f n ∧
      q.f n ≫ e.inv.f n = ModuleCat.ofHom (shuffle R X Y n) ≫ p.f n

def Compares (R : Type u) [CommRing R] (P : TwoSubspaces.{w}) : Prop :=
  ∃ e : HomotopyEquiv (sumQuotient R P) (ordinary R R P.unionPair),
    e.hom = sumToUnion R P

/-- Homological excisiveness of the two pieces in their union. Allow any
presentation of the small subcomplex, requiring exactly the sum as image. -/
def Excisive (R : Type u) [CommRing R] (P : TwoSubspaces.{w}) : Prop :=
  ∃ (K : ChainComplex (ModuleCat.{max u w} R) ℤ)
    (i : K ⟶ ordinaryComplex R R P.unionPair.sub), Mono i ∧ QuasiIso i ∧
    ∀ n, ((i ≫ inclusion (ordinaryFunctor R R) P.unionPair).f n).hom.range =
      ((sumInclusion R P).f n).hom.range

def excisiveComparison_type : Prop := ∀ (R : Type u) [CommRing R] (P : TwoSubspaces.{w}),
  Excisive R P → Compares R P

def openComparison_type : Prop := ∀ (R : Type u) [CommRing R] (P : TwoSubspaces.{w}),
  P.IsOpen → Compares R P

/-- Homotopy domination of triples suffices. In particular one can enlarge
the sides to open neighborhoods and deform them back into the sides. -/
def deformationComparison_type : Prop := ∀ (R : Type u) [CommRing R]
    (P Q : TwoSubspaces.{w}) (f : P.Map Q) (g : Q.Map P)
    (H : TopCat.Homotopy (𝟙 P.space) (f.map ≫ g.map)),
    (∀ (t : unitInterval) (x : P.left), H (t,x.val) ∈ P.left) →
    (∀ (t : unitInterval) (x : P.right), H (t,x.val) ∈ P.right) →
    (Q.IsOpen ∨ Excisive R Q) → Compares R P

end JointTopology.EZSpec
