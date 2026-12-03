import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.ReducedBar
import Mathlib.Algebra.DirectSum.Ring
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.EilenbergZilber

/-! The singular cross product and Pontryagin products of a reduced Segal bar. -/

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial DirectSum TensorProduct Topology

universe u

namespace KTheoryFoundations.PontryaginHomologySpec

open ReducedBarSpec
open TopologyModelSpec (integralHomology loopBasepoint)
open P202Specs.EilenbergZilber (ordinaryHomologyIso)
open P202Specs.AlexanderWhitney (productSpace)

abbrev row (X : ReducedSimplicialBar.{u}) (n : ℕ) : TopCat.{u} :=
  (realizedRows X).space.obj (op ⦋n⦌)

abbrev monoidSpace (X : ReducedSimplicialBar.{u}) : TopCat.{u} := row X 1

abbrev completedSpace (X : ReducedSimplicialBar.{u}) : TopCat.{u} :=
  TopCat.of (groupCompletion (realizedRows X))

/-- The binary Segal comparison uses the ordinary product of the first row. -/
def productInput (X : ReducedSimplicialBar.{u}) :
    row X 2 ⟶ productSpace (monoidSpace X) (monoidSpace X) :=
  let p (i : Fin 2) := (realizedRows X).space.map (SimplexCategory.mkOfSucc i).op
  @TopCat.ofHom _ _ (row X 2).str (productSpace (monoidSpace X) (monoidSpace X)).str
    ⟨fun x ↦ (p 0 x, p 1 x), (p 0).hom.continuous.prodMk (p 1).hom.continuous⟩

/-- The middle face gives the product of the consecutive edges. -/
def productOutput (X : ReducedSimplicialBar.{u}) : row X 2 ⟶ monoidSpace X :=
  (realizedRows X).space.map (SimplexCategory.δ (1 : Fin 3)).op

/-- Loop concatenation is the product on the completion. -/
def loopProduct (M : ReducedSimplicialBar.{u}) :
    productSpace (completedSpace M) (completedSpace M) ⟶ completedSpace M :=
  @TopCat.ofHom _ _ (productSpace (completedSpace M) (completedSpace M)).str
    (completedSpace M).str ⟨fun p ↦ p.1.trans p.2, Path.continuous_trans⟩

abbrev H (X : TopCat.{u}) (n : ℕ) : Type u := (integralHomology (n : ℤ)).obj X

abbrev Hmap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :=
  (integralHomology (n : ℤ)).map f

/-- The integral external product given by the singular shuffle. -/
def cross {X Y : TopCat.{u}} (p q : ℕ) (a : H X p) (b : H Y q) :
    H (productSpace X Y) (p + q) :=
  (ordinaryHomologyIso ℤ (productSpace X Y) (p + q)).inv
    ((P202.EilenbergZilber.externalProductData ℤ).map X Y p q
      ((ordinaryHomologyIso ℤ X p).hom a ⊗ₜ[ℤ] (ordinaryHomologyIso ℤ Y q).hom b))

/-- The degree-zero class of a point, represented by its constant simplex. -/
def pointClass (X : TopCat.{u}) (x : X) : H X 0 :=
  let C := P202Specs.SingularChains.complex ℤ ℤ X
  let e := C.iCyclesIso 0 0 ChainComplex.next_nat_zero (C.shape 0 0 (by simp))
  (ordinaryHomologyIso ℤ X 0).inv
    (C.homologyπ 0 (e.inv (Finsupp.single ((X.toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ x)) 1)))

/-- The actual graded Pontryagin product of the first row, specified on
homogeneous classes by the binary Segal span and the singular cross product. -/
def IsSourcePontryagin (M : ReducedSimplicialBar.{u})
    (r : DirectSum.GRing (H (monoidSpace M))) : Prop :=
  letI := r
  GradedMonoid.GOne.one (A := H (monoidSpace M)) =
      pointClass (monoidSpace M) (monoidalUnit (realizedRows M)) ∧
    ∀ (p q : ℕ) (a : H (monoidSpace M) p) (b : H (monoidSpace M) q),
      ∃ c : H ((realizedRows M).space.obj (op ⦋2⦌)) (p + q),
        Hmap (productInput M) (p + q) c = cross p q a b ∧
        ∀ c' : H ((realizedRows M).space.obj (op ⦋2⦌)) (p + q),
          Hmap (productInput M) (p + q) c' = cross p q a b →
          GradedMonoid.GMul.mul a b = Hmap (productOutput M) (p + q) c'

/-- On the completion the Pontryagin product is induced by concatenation. -/
def IsLoopPontryagin (M : ReducedSimplicialBar.{u})
    (r : DirectSum.GRing (H (completedSpace M))) : Prop :=
  letI := r
  GradedMonoid.GOne.one (A := H (completedSpace M)) =
      pointClass (completedSpace M) (loopBasepoint (basepoint (realizedRows M))) ∧
    ∀ (p q : ℕ) (a : H (completedSpace M) p) (b : H (completedSpace M) q),
      GradedMonoid.GMul.mul a b = Hmap (loopProduct M) (p + q) (cross p q a b)


/-- The change of parenthesization on ordinary products. -/
def productAssoc (A B C : TopCat.{u}) :
    productSpace (productSpace A B) C ⟶ productSpace A (productSpace B C) :=
  TopCat.ofHom ⟨fun x ↦ (x.1.1, x.1.2, x.2),
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩

def sliceLeft {A B : TopCat.{u}} (a : A) : B ⟶ productSpace A B :=
  TopCat.ofHom ⟨fun b ↦ (a, b), continuous_const.prodMk continuous_id⟩

def sliceRight {A B : TopCat.{u}} (b : B) : A ⟶ productSpace A B :=
  TopCat.ofHom ⟨fun a ↦ (a, b), continuous_id.prodMk continuous_const⟩

/-- Transport a class along equality of its natural-number degree. -/
def regrade {A : TopCat.{u}} {n m : ℕ} (h : n = m) (a : H A n) : H A m :=
  h ▸ a

def crossAssociative : Prop :=
  ∀ (A B C : TopCat.{u}) (p q r : ℕ) (a : H A p) (b : H B q) (c : H C r),
    regrade (Nat.add_assoc p q r)
      (Hmap (productAssoc A B C) ((p + q) + r) (cross (p + q) r (cross p q a b) c)) =
    cross p (q + r) a (cross q r b c)

def crossExchange : Prop :=
  ∀ (A B : TopCat.{u}) (p q : ℕ) (a : H A p) (b : H B q),
    regrade (Nat.add_comm p q)
      (Hmap (P202.ShuffleBoundary.swapMap A B) (p + q) (cross p q a b)) =
    (-1 : ℤ) ^ (p * q) • cross q p b a

def crossPointLeft : Prop :=
  ∀ (A B : TopCat.{u}) (a : A) (n : ℕ) (b : H B n),
    regrade (Nat.zero_add n) (cross 0 n (pointClass A a) b) = Hmap (sliceLeft a) n b

def crossPointRight : Prop :=
  ∀ (A B : TopCat.{u}) (b : B) (n : ℕ) (a : H A n),
    cross n 0 a (pointClass B b) = Hmap (sliceRight b) n a

def productInputHomologyIso : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X →
    ∀ n : ℕ, IsIso (Hmap (productInput X) n)

def sourcePontryagin : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}), IsSegal X →
    ∃ R : DirectSum.GRing (H (monoidSpace X)), IsSourcePontryagin X R

def loopPontryagin : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}),
    ∃ R : DirectSum.GRing (H (completedSpace X)), IsLoopPontryagin X R

/-- Symmetry of the binary span over the actual product and middle face
makes every component class central in the total Pontryagin ring. -/
def componentClassCentral : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (R : DirectSum.GRing (H (monoidSpace X))),
    IsSourcePontryagin X R → IsSegal X →
    (∃ t : row X 2 ⟶ row X 2,
      t ≫ productInput X = productInput X ≫
        P202.ShuffleBoundary.swapMap (monoidSpace X) (monoidSpace X) ∧
      t ≫ productOutput X = productOutput X) →
    letI := R
    ∀ (x : monoidSpace X) (a : ⨁ n : ℕ, H (monoidSpace X) n),
      DirectSum.of (H (monoidSpace X)) 0 (pointClass (monoidSpace X) x) * a =
        a * DirectSum.of (H (monoidSpace X)) 0 (pointClass (monoidSpace X) x)

/-- The class of the reversed loop is the two-sided multiplicative inverse. -/
def loopClassInverse : Prop :=
  ∀ (X : ReducedSimplicialBar.{u}) (R : DirectSum.GRing (H (completedSpace X))),
    IsLoopPontryagin X R →
    letI := R
    ∀ p : groupCompletion (realizedRows X),
      let a := DirectSum.of (H (completedSpace X)) 0 (pointClass (completedSpace X) p)
      let b := DirectSum.of (H (completedSpace X)) 0 (pointClass (completedSpace X) p.symm)
      a * b = 1 ∧ b * a = 1

end KTheoryFoundations.PontryaginHomologySpec
