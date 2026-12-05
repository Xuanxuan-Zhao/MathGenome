import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.Products.CohomologyCrossProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.GoodPairQuotient

/-! The absolute graded-algebra clause of the cohomological Künneth theorem. -/

noncomputable section

open CategoryTheory Opposite HomologicalComplex
open scoped DirectSum TensorProduct
open P202Specs.SingularChains (ordinaryFunctor)
open P202Specs.RelativeSingularChains
open P202Specs.RelativeCupProduct (HR forget relativePullback)
open P202Specs.CohomologyPairs (dualComplexFunctor)
open P202Specs.CupProduct
open P202Specs.GoodPairQuotient (emptyPair)
open P202Specs.AlexanderWhitney (Diagonal productSpace firstProjection secondProjection)
open Top03.Products.Expected (productSubspaces)

namespace Top03Specs.AbsoluteProductAlgebra

universe u v
variable (k : Type u) [CommRing k]

/-- The established ordinary cup algebra and its canonical pullbacks. -/
abbrev cupRing : NaturalCohomologyRing.{u,v} k :=
  P202.CupProduct.naturalCupRing k P202.EilenbergZilber.equivalence

local instance ordinaryGradedRing (X : TopCat.{v}) : DirectSum.GRing (H k X) :=
  ((cupRing k).ring X).gradedRing

local instance ordinaryGradedAlgebra (X : TopCat.{v}) : DirectSum.GAlgebra k (H k X) :=
  ((cupRing k).ring X).algebra

/-- Dualizing the inverse of the empty-relative chain isomorphism gives
the map from empty-relative to ordinary cohomology. -/
def emptyCohomology (X : TopCat.{v}) (n : ℕ) : HR k (emptyPair X) n ≃ₗ[k] H k X n :=
  ((homologyFunctor _ _ (n : ℤ)).mapIso
    ((dualComplexFunctor k k (ComplexShape.down ℤ)).mapIso
      (P202.GoodPairQuotient.emptyRelativeIso k X).symm.op)).toLinearEquiv

def emptyMap {X Y : TopCat.{v}} (f : X ⟶ Y) : emptyPair X ⟶ emptyPair Y :=
  ⟨f, fun _ hx => hx.elim⟩

theorem empty_open (X : TopCat.{v}) : IsOpen (emptyPair X).subspace := isOpen_empty

def empty_quotient_type : Prop :=
  ∀ (k : Type u) [CommRing k] (X : TopCat.{v}) (n : ℕ),
    (emptyCohomology k X n).toLinearMap = forget k (emptyPair X) n

def empty_natural_type : Prop :=
  ∀ (k : Type u) [CommRing k] {X Y : TopCat.{v}} (f : X ⟶ Y) (n : ℕ)
    (a : HR k (emptyPair Y) n),
    emptyCohomology k X n (relativePullback k (emptyMap f) n a) =
      hPullback k f n (emptyCohomology k Y n a)

def emptyUnion (X Y : TopCat.{v}) :
    (productSubspaces (emptyPair X) (emptyPair Y)).unionPair = emptyPair (productSpace X Y) := by
  have h : Prod.fst ⁻¹' (∅ : Set X) ∪ Prod.snd ⁻¹' (∅ : Set Y) = (∅ : Set (X × Y)) := by
    rw [Set.preimage_empty, Set.preimage_empty, Set.union_empty]
  exact congrArg (fun s : Set (X × Y) => Pair.mk (productSpace X Y) s) h

abbrev Bidegree (X Y : TopCat.{v}) (i : ℕ × ℕ) := H k X i.1 ⊗[k] H k Y i.2
abbrev Grade (X Y : TopCat.{v}) (n : ℕ) :=
  ⨁ i : Diagonal n, Bidegree k X Y i.val
abbrev Total (X Y : TopCat.{v}) := ⨁ n : ℕ, Grade k X Y n

/-- The relative product with both subspaces empty, transported by
the actual maps to and from absolute cohomology. -/
def cross (X Y : TopCat.{v}) (p q : ℕ) :
    Bidegree k X Y (p,q) →ₗ[k] H k (productSpace X Y) (p+q) :=
  forget k (productSubspaces (emptyPair X) (emptyPair Y)).unionPair (p+q) ∘ₗ
    Top03Specs.CohomologyCrossProduct.product_value k (emptyPair X) (emptyPair Y)
      (empty_open X) (empty_open Y) p q ∘ₗ
    TensorProduct.map (emptyCohomology k X p).symm.toLinearMap
      (emptyCohomology k Y q).symm.toLinearMap

def crossGrade (X Y : TopCat.{v}) (n : ℕ) :
    Grade k X Y n →ₗ[k] H k (productSpace X Y) n :=
  DirectSum.toModule k _ _ fun i =>
    cast (congrArg (fun m => Bidegree k X Y i.val →ₗ[k] H k (productSpace X Y) m) i.property)
      (cross k X Y i.val.1 i.val.2)

def crossTotal (X Y : TopCat.{v}) : Total k X Y →ₗ[k] HStar k (productSpace X Y) :=
  DirectSum.lmap (crossGrade k X Y)

def cross_cup_type : Prop :=
  ∀ (k : Type u) [CommRing k] (X Y : TopCat.{v}) (p q : ℕ)
    (a : H k X p) (b : H k Y q),
    cross k X Y p q (a ⊗ₜ[k] b) = ((cupRing k).ring (productSpace X Y)).product p q
      (hPullback k (firstProjection X Y) p a) (hPullback k (secondProjection X Y) q b)

/-- A pure tensor inserted in its prescribed total degree and bidegree. -/
def pure (X Y : TopCat.{v}) (p q : ℕ) (a : H k X p) (b : H k Y q) : Total k X Y :=
  DirectSum.of (Grade k X Y) (p+q)
    (DirectSum.of (fun i : Diagonal (p+q) => Bidegree k X Y i.val)
      ⟨(p,q), rfl⟩ (a ⊗ₜ[k] b))

def cupUnit (X : TopCat.{v}) : H k X 0 := GradedMonoid.GOne.one

def homogeneous_mul_type : Prop :=
  ∀ (k : Type u) [CommRing k] (X Y : TopCat.{v}) (p q p' q' : ℕ)
    (a : H k X p) (b : H k Y q) (a' : H k X p') (b' : H k Y q'),
    (show (p+q)+(p'+q') = (p+p')+(q+q') by omega) ▸
      ((cupRing k).ring (productSpace X Y)).product (p+q) (p'+q')
        (cross k X Y p q (a ⊗ₜ[k] b)) (cross k X Y p' q' (a' ⊗ₜ[k] b')) =
    (-1 : ℤ)^(q*p') • cross k X Y (p+p') (q+q')
      (((cupRing k).ring X).product p p' a a' ⊗ₜ[k] ((cupRing k).ring Y).product q q' b b')

def homogeneous_one_type : Prop :=
  ∀ (k : Type u) [CommRing k] (X Y : TopCat.{v}),
    cross k X Y 0 0 (cupUnit k X ⊗ₜ[k] cupUnit k Y) = cupUnit k (productSpace X Y)

/-- A graded algebra on the diagonal sum with its existing scalar action. -/
structure ProductAlgebra (X Y : TopCat.{v}) where
  gradedRing : DirectSum.GRing (Grade k X Y)
  algebra : letI := gradedRing; DirectSum.GAlgebra k (Grade k X Y)
  one_eq : letI := gradedRing
    (1 : Total k X Y) = pure k X Y 0 0 (cupUnit k X) (cupUnit k Y)
  mul_pure : letI := gradedRing
    ∀ (p q p' q' : ℕ) (a : H k X p) (b : H k Y q) (a' : H k X p') (b' : H k Y q'),
      pure k X Y p q a b * pure k X Y p' q' a' b' =
        (-1 : ℤ)^(q*p') • pure k X Y (p+p') (q+q')
          (((cupRing k).ring X).product p p' a a') (((cupRing k).ring Y).product q q' b b')
  cross_one : letI := gradedRing
    crossTotal k X Y 1 = 1
  cross_mul : letI := gradedRing
    ∀ x y : Total k X Y, crossTotal k X Y (x * y) = crossTotal k X Y x * crossTotal k X Y y

def product_algebra_type : Prop :=
  ∀ (k : Type u) [CommRing k] (X Y : TopCat.{v}), Nonempty (ProductAlgebra k X Y)

/-- Bundle the canonical cross product for use in the isomorphism theorem. -/
def ProductAlgebra.crossAlgHom {X Y : TopCat.{v}} (A : ProductAlgebra k X Y) :
    letI := A.gradedRing
    letI := A.algebra
    Total k X Y →ₐ[k] HStar k (productSpace X Y) := by
  letI := A.gradedRing
  letI := A.algebra
  exact AlgHom.ofLinearMap (crossTotal k X Y) A.cross_one A.cross_mul

end Top03Specs.AbsoluteProductAlgebra
