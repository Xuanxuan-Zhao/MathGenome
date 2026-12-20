import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.CoverComplex
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Topology.Cohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.SmallChainEquivalence
import Mathlib.Algebra.Homology.Embedding.ExtendHomology

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.SmallChainHomology P202Specs.SmallChainEquivalence
open P202Specs.CohomologyPairs
open Geo0702.CoverComplex.Spec

namespace Geo0702.SmallCochains.Spec

universe u v w z
variable (R : Type u) [CommRing R]
variable {ι : Type v} {κ : Type z} [LinearOrder ι] [LinearOrder κ]
variable {P Q : Pair.{w}}

abbrev dualNat := dualComplexFunctor R R (ComplexShape.down ℕ)

abbrev smallRelativeDual (U : OpenCover P.space ι) :=
  (dualNat R).obj (op (smallRelativeComplex R U P.subspace))

abbrev smallAbsoluteDual {X : TopCat.{w}} (U : OpenCover X ι) :=
  (dualNat R).obj (op (smallComplex R U))

abbrev integerGrading (K : CochainComplex (ModuleCat.{max u w} R) ℕ) :=
  K.extend ComplexShape.embeddingUpNat

def generator (U : OpenCover P.space ι) (n : ℕ) (s : SmallSimplex P U n) :
    (smallComplex R U).X n :=
  (Finsupp.supportedEquivFinsupp _).symm (Finsupp.single s 1)

def quotientGenerator (U : OpenCover P.space ι) (n : ℕ) (s : SmallSimplex P U n) :
    (smallRelativeComplex R U P.subspace).X n :=
  (cokernel.π (smallSubspaceInclusion R U P.subspace)).f n (generator R U n s)

def evalSmall (U : OpenCover P.space ι) (n : ℕ)
    (a : (smallRelativeDual R U).X n) (s : SmallSimplex P U n) : R :=
  (show (smallRelativeComplex R U P.subspace).X n →ₗ[R] R from a)
    (quotientGenerator R U n s)

def coordinates_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P : Pair.{w})
    (ι : Type v) [LinearOrder ι] (U : OpenCover P.space ι) (n : ℕ),
    ∃ e : (smallRelativeDual R U).X n ≃ₗ[R] Small R P U n,
      ∀ a s, (e a).1 s = evalSmall R U n a s

def coboundary_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P : Pair.{w})
    (ι : Type v) [LinearOrder ι] (U : OpenCover P.space ι) (n : ℕ)
    (a : (smallRelativeDual R U).X n) (b : Small R P U n),
    (∀ s, b.1 s = evalSmall R U n a s) →
    ∀ s, (smallD R U n b).1 s =
      evalSmall R U (n+1) ((smallRelativeDual R U).d n (n+1) a) s

def compareRelative_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P : Pair.{w})
    (ι : Type v) [LinearOrder ι] (U : OpenCover P.space ι),
    ∃ e : HomotopyEquiv (relativeCochains R R P) (integerGrading R (smallRelativeDual R U)),
      (∀ n : ℤ, IsIso (homologyMap e.hom n)) ∧
      ∀ (n : ℕ) a (s : SmallSimplex P U n),
        evalSmall R U n
          (((smallRelativeDual R U).extendXIso ComplexShape.embeddingUpNat
            (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)).hom
            (e.hom.f (n : ℤ) a)) s =
          Geo0702.Cohomology.Spec.relativeSimplexValue P n a s.1

def compareAbsolute_type : Prop :=
  ∀ (R : Type u) [CommRing R] (X : TopCat.{w})
    (ι : Type v) [LinearOrder ι] (U : OpenCover X ι),
    ∃ e : HomotopyEquiv (ordinaryCochains R R X) (integerGrading R (smallAbsoluteDual R U)),
      (∀ n : ℤ, IsIso (homologyMap e.hom n)) ∧
      ∀ (n : ℕ) a (s : SmallSimplex (AbsolutePair X) U n),
        (show (smallComplex R U).X n →ₗ[R] R from
          ((smallAbsoluteDual R U).extendXIso ComplexShape.embeddingUpNat
            (show ComplexShape.embeddingUpNat.f n = (n : ℤ) from rfl)).hom
            (e.hom.f (n : ℤ) a)) (generator (P := AbsolutePair X) R U n s) =
          Geo0702.Cohomology.Spec.simplexValue X n a s.1

def pullback_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P Q : Pair.{w})
    (ι : Type v) (κ : Type z) [LinearOrder ι] [LinearOrder κ]
    (U : OpenCover P.space ι) (V : OpenCover Q.space κ) (f : Subordinate U V)
    (n : ℕ) (a : (smallRelativeDual R V).X n) (b : Small R Q V n),
    (∀ s, b.1 s = evalSmall R V n a s) →
    ∀ s : SmallSimplex P U n, (smallPullback R f n b).1 s =
      evalSmall R V n a ⟨mapSimplex f.map.map s.1, by
        obtain ⟨i, hi⟩ := s.2
        exact ⟨f.index i, map_supported _ (f.mapsTo i) hi⟩⟩

def coefficientValues {S : Type u} [CommRing S] (g : R →+ S)
    (U : OpenCover P.space ι) (n : ℕ) : Small R P U n →+ Small S P U n where
  toFun a := ⟨fun s => g (a.1 s), fun s hs => by
    change g (a.1 s) = 0
    rw [a.property s hs, map_zero]⟩
  map_zero' := by apply Subtype.ext; funext s; exact map_zero g
  map_add' a b := by apply Subtype.ext; funext s; exact map_add g _ _

def coefficientChange_type : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] (g : R →+ S)
    (P : Pair.{w}) (ι : Type v) [LinearOrder ι] (U : OpenCover P.space ι)
    (n : ℕ) (a : Small R P U n),
    coefficientValues R g U (n+1) (smallD R U n a) =
      smallD S U n (coefficientValues R g U n a)

/-- The degreewise coordinates of ordinary restriction commute with pullback. -/
def restrictionPullback_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P Q : Pair.{w})
    (ι : Type v) (κ : Type z) [LinearOrder ι] [LinearOrder κ]
    (U : OpenCover P.space ι) (V : OpenCover Q.space κ) (f : Subordinate U V)
    (n : ℕ) (a : (relativeCochains R R Q).X (n : ℤ)) (b : Small R Q V n),
    (∀ s : SmallSimplex Q V n, b.1 s =
      Geo0702.Cohomology.Spec.relativeSimplexValue Q n a s.1) →
    ∀ s : SmallSimplex P U n, (smallPullback R f n b).1 s =
      Geo0702.Cohomology.Spec.relativeSimplexValue P n
        (((relativeCochainFunctor R R).map f.map.op).f (n : ℤ) a) s.1

/-- Restricting a coefficient change sends each small simplex value through the same map. -/
def restrictionCoefficients_type : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] (g : R →+ S)
    (F : Geo0702.Cohomology.Spec.CoefficientMaps.{u,w} g)
    (P : Pair.{w}) (ι : Type v) [LinearOrder ι] (U : OpenCover P.space ι)
    (n : ℕ) (a : (relativeCochains R R P).X (n : ℤ)) (b : Small R P U n),
    (∀ s : SmallSimplex P U n, b.1 s =
      Geo0702.Cohomology.Spec.relativeSimplexValue P n a s.1) →
    ∀ s : SmallSimplex P U n, (coefficientValues R g U n b).1 s =
      Geo0702.Cohomology.Spec.relativeSimplexValue P n ((F.relative P).f (n : ℤ) a) s.1

/-- The grading bridge, including the endpoint in degree zero and the zero
cohomology of all negative degrees. -/
def grading_type : Prop :=
  ∀ (R : Type u) [CommRing R] (P : Pair.{w}) (ι : Type v) [LinearOrder ι]
    (U : OpenCover P.space ι),
    (∀ n : ℕ, Nonempty ((integerGrading R (smallRelativeDual R U)).homology (n : ℤ) ≅
      (smallRelativeDual R U).homology n)) ∧
    (∀ n : ℤ, n < 0 → IsZero ((integerGrading R (smallRelativeDual R U)).homology n))

end Geo0702.SmallCochains.Spec
