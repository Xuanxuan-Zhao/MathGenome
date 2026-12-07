import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowMovingLemma
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RationalInvarianceOfProperProducts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowFirstChernAction
import Mathlib.Algebra.DirectSum.Ring

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped DirectSum

universe u

namespace Specs.SchemeFoundations.ChowIntersectionRing

open _root_.SchemeFoundations.ChowCycleSpecs
open _root_.SchemeFoundations.LineBundleSpecs (LineBundle)
open ClassicalProjectiveMorphisms (ClassicallyProjective)
open ProperIntersectionTorCycle (CyclesMeetProperly cycleProduct)
open ChowFirstChernAction (cycleClass IsChernAction)

noncomputable section

variable {X : Scheme.{u}}

/-- Codimension grading on a component of dimension `n`. -/
abbrev GradedChow (X : Scheme.{u}) [IsNoetherian X] (n : ℕ) (j : ℤ) :=
  Chow X ((n : ℤ) - j)

def fundamentalCycle [IsIntegral X] (n : ℕ)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) : Cycles X ((n : ℤ) - 0) :=
  Finsupp.single ⟨genericPoint X, by
    unfold HasDimension pointDim
    constructor
    · omega
    · rw [genericPoint_closure]
      exact ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq _).trans hn⟩ 1

def fundamentalClass [IsIntegral X] [IsNoetherian X] (n : ℕ)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) : GradedChow X n 0 :=
  cycleClass _ (fundamentalCycle n hn)

/-- Proper cycle multiplication, expressed in the codimension grading. -/
def gradedCycleProduct [IsNoetherian X] (n : ℕ) {i j : ℤ}
    (a : Cycles X ((n : ℤ) - i)) (b : Cycles X ((n : ℤ) - j)) :
    Cycles X ((n : ℤ) - (i + j)) :=
  cast (congrArg (Cycles X) (by omega)) (cycleProduct n a b)

def IsChowProduct [IsNoetherian X] (n : ℕ) {i j : ℤ}
    (m : GradedChow X n i → GradedChow X n j → GradedChow X n (i + j)) : Prop :=
  ∀ a b, CyclesMeetProperly n a b →
    m (cycleClass _ a) (cycleClass _ b) = cycleClass _ (gradedCycleProduct n a b)

def productExistsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ n : ℕ, topologicalKrullDim X = (n : WithBot ℕ∞) →
    ∃ hX : IsNoetherian X, letI := hX
      ∀ i j : ℤ, ∃! m, IsChowProduct (X := X) n (i := i) (j := j) m

/-- The graded multiplication is specified on every proper pair, and the
unit is the class of the ambient integral component. -/
def IsIntersectionRing [IsIntegral X] [IsNoetherian X] (n : ℕ)
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (R : DirectSum.GCommRing (GradedChow X n)) : Prop :=
  (∀ i j : ℤ, IsChowProduct n (i := i) (j := j) R.mul) ∧
    R.one = fundamentalClass n hn

def intersectionRingType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ n : ℕ, (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) →
    ∃ hX : IsNoetherian X, letI := hX
      ∃ R : DirectSum.GCommRing (GradedChow X n), IsIntersectionRing n hn R

/-- The divisor class of a line bundle is its first Chern action on `[X]`.
Here the result of multiplying in degree `1 + j` is identified with
the dimension grade `n - j - 1` of that action. -/
def chernIsMultiplicationType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ n : ℕ, (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) →
    ∃ hX : IsNoetherian X, letI := hX
      ∀ (R : DirectSum.GCommRing (GradedChow X n)), IsIntersectionRing n hn R →
      ∀ (L : LineBundle X) (j : ℤ)
        (D : Chow X (n : ℤ) →+ Chow X ((n : ℤ) - 1))
        (C : GradedChow X n j →+ Chow X ((n : ℤ) - j - 1)),
        IsChernAction L (n : ℤ) D → IsChernAction L ((n : ℤ) - j) C →
        ∀ a : GradedChow X n j,
          C a = cast (congrArg (Chow X) (by omega))
            (R.mul (i := 1) (j := j)
              (D (cast (congrArg (Chow X) (by omega)) (fundamentalClass n hn))) a)

/-- A finite presentation of the connected components as open and closed integral
subschemes. Dimensions are measured on each component. -/
structure ComponentPresentation {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    (ι : Type u) where
  scheme : ι → Scheme.{u}
  inclusion : ∀ i, scheme i ⟶ X
  isOpen : ∀ i, IsOpenImmersion (inclusion i)
  isClosed : ∀ i, IsClosedImmersion (inclusion i)
  integral : ∀ i, IsIntegral (scheme i)
  noetherian : ∀ i, IsNoetherian (scheme i)
  smooth : ∀ i, Smooth (inclusion i ≫ p)
  projective : ∀ i, ClassicallyProjective (inclusion i ≫ p)
  dim : ι → ℕ
  dimension : ∀ i, topologicalKrullDim (scheme i) = (dim i : WithBot ℕ∞)
  disjoint : Pairwise fun i j => Disjoint (Set.range (inclusion i)) (Set.range (inclusion j))
  cover : (⋃ i, Set.range (inclusion i)) = Set.univ

def smoothProjectiveComponentsType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∃ (ι : Type u) (_ : Finite ι), Nonempty (ComponentPresentation p ι)

abbrev ComponentChow {k : Type u} [Field k] {p : X ⟶ Spec (.of k)} {ι : Type u}
    (E : ComponentPresentation p ι) (i : ι) (j : ℤ) : Type u :=
  letI := E.noetherian i
  GradedChow (E.scheme i) (E.dim i) j

/-- The componentwise grading is used even when the dimensions differ. The
algebra in each grade is the finite product of the component groups. -/
def componentwiseRingType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    {p : X ⟶ Spec (.of k)} {ι : Type u} [Finite ι] (E : ComponentPresentation p ι),
    letI (i : ι) := E.noetherian i
    letI (i : ι) := E.integral i
    ∀ (R : ∀ i, DirectSum.GCommRing (ComponentChow E i)),
      (∀ i, IsIntersectionRing (E.dim i) (E.dimension i) (R i)) →
      ∃ S : DirectSum.GCommRing (fun j : ℤ => ∀ i, ComponentChow E i j),
        (∀ (a b : ℤ) (x : ∀ i, ComponentChow E i a) (y : ∀ i, ComponentChow E i b)
          (i : ι), S.mul x y i = (R i).mul (x i) (y i)) ∧
        ∀ i : ι, S.one i = fundamentalClass (E.dim i) (E.dimension i)

/-- The dimensional Chow quotient splits by the clopen component inclusions.
The coordinates send a pushed cycle class to the corresponding single entry. -/
def IsChowDecomposition {k : Type u} [Field k] {p : X ⟶ Spec (.of k)}
    {ι : Type u} (E : ComponentPresentation p ι) [IsNoetherian X]
    (e : ∀ r : ℤ, Chow X r ≃+ (∀ i : ι, @Chow (E.scheme i) (E.noetherian i) r)) :
    Prop := by
  classical
  exact ∀ (r : ℤ) (i : ι) (a : Cycles (E.scheme i) r),
    letI := E.noetherian i
    letI := E.isClosed i
    e r (cycleClass r (properPush (E.inclusion i) r a)) = Pi.single i (cycleClass r a)

def chowDecompositionType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
    {ι : Type u} [Finite ι] (E : ComponentPresentation p ι) [IsNoetherian X],
    ∃ e, IsChowDecomposition E e

/-- A component coordinate of the actual first Chern action on the dimensional
Chow quotient is multiplication by the divisor class on that component.
The input has component codimension `j` and the output has codimension `1 + j`. -/
def componentwiseChernIsMultiplicationType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    ∀ {ι : Type u} [Finite ι] (E : ComponentPresentation p ι) [IsNoetherian X],
    ∀ (e : ∀ r : ℤ, Chow X r ≃+ (∀ i : ι, @Chow (E.scheme i) (E.noetherian i) r)),
      IsChowDecomposition E e →
    letI (i : ι) := E.noetherian i
    letI (i : ι) := E.integral i
    ∀ (i : ι) (R : DirectSum.GCommRing (ComponentChow E i)),
      IsIntersectionRing (E.dim i) (E.dimension i) R →
    ∀ (L : LineBundle X) (M : LineBundle (E.scheme i)),
      Nonempty (M.val ≅ (Scheme.Modules.pullback (E.inclusion i)).obj L.val) →
    ∀ (j : ℤ),
      let n : ℤ := E.dim i
      ∀ (D : Chow (E.scheme i) n →+ Chow (E.scheme i) (n - 1))
        (C : Chow X (n - j) →+ Chow X (n - j - 1)),
        IsChernAction M n D → IsChernAction L (n - j) C →
        ∀ a : Chow X (n - j),
          e (n - j - 1) (C a) i = cast (congrArg (Chow (E.scheme i)) (by omega))
            (R.mul (i := 1) (j := j)
              (D (cast (congrArg (Chow (E.scheme i)) (by omega))
                (fundamentalClass (E.dim i) (E.dimension i))))
              (e (n - j) a i))

end

end Specs.SchemeFoundations.ChowIntersectionRing
