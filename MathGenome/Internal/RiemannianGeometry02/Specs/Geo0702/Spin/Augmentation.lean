import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.SmallCochains
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TotalComparison
import Mathlib.Algebra.Category.ModuleCat.Ulift
import Mathlib.Topology.Homotopy.Contractible

noncomputable section

open CategoryTheory HomologicalComplex HomologicalComplex₂ ComplexShape
open P202Specs.RelativeSingularChains P202Specs.SmallChainHomology P202Specs.CohomologyPairs
open Geo0702.CoverComplex.Spec

namespace Geo0702.Augmentation.Spec

universe u v w
variable {R : Type u} [CommRing R] {ι : Type v} [LinearOrder ι]
variable {P : Pair.{w}} (U : OpenCover P.space ι)

def exactRows_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι) (q : ℕ),
    Function.Injective (smallAugmentation R U q) ∧
    Function.Exact (smallAugmentation R U q) (horizontal R U 0 q) ∧
    ∀ p, Function.Exact (horizontal R U p q) (horizontal R U (p+1) q)

abbrev CC (R : Type u) [CommRing R] := CochainComplex (ModuleCat.{max u v w} R) ℕ

structure CoverGrid (R : Type u) [CommRing R] where
  grid : Grid (ModuleCat.{max u v w} R)
  coords : ∀ p q, (grid.X p).X q ≅ ModuleCat.of R (C R P U p q)
  horizontal_eq : ∀ p q, (coords p q).hom ≫ ModuleCat.ofHom (horizontal R U p q) =
    (grid.d p (p+1)).f q ≫ (coords (p+1) q).hom
  vertical_eq : ∀ p q, (coords p q).hom ≫ ModuleCat.ofHom (vertical R U p q) =
    (grid.X p).d q (q+1) ≫ (coords p (q+1)).hom

abbrev liftedRelative (R : Type u) [CommRing R] (P : Pair.{w}) :=
  ((ModuleCat.uliftFunctor.{v, max u w} R).mapHomologicalComplex (up ℤ)).obj
    (relativeCochains R R P)

def relativeComparison_type : Prop :=
  ∀ (R : Type u) [CommRing R] {P : Pair.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover P.space ι),
    ∃ K : CoverGrid U R, ∃ A : CC.{u,v,w} R,
    ∃ e : ∀ n, A.X n ≃ₗ[R] Small R P U n,
    ∃ a : A ⟶ total K.grid,
    ∃ r : liftedRelative.{u,v,w} R P ⟶ A.extend embeddingUpNat,
      (∀ n x, e (n+1) (A.d n (n+1) x) = smallD R U n (e n x)) ∧
      (∀ n, a.f n = ModuleCat.ofHom (smallAugmentation R U n ∘ₗ (e n).toLinearMap) ≫
        (K.coords 0 n).inv ≫ K.grid.ιTotal (up ℕ) 0 n n (Nat.zero_add n)) ∧
      (∀ (n : ℕ) x (s : SmallSimplex P U n),
        (e n ((A.extendXIso embeddingUpNat
          (show embeddingUpNat.f n = (n : ℤ) from rfl)).hom (r.f (n : ℤ) x))).1 s =
        Geo0702.Cohomology.Spec.relativeSimplexValue P n x.down s.1) ∧
      QuasiIso (r ≫ (embeddingUpNat.extendFunctor _).map a)

def GoodCover {X : TopCat.{w}} (U : OpenCover X ι) : Prop :=
  ∀ p (t : Tuple ι p), (intersection (P := AbsolutePair X) U t).Nonempty →
    ContractibleSpace (intersection (P := AbsolutePair X) U t)

def nerveComparison_type : Prop :=
  ∀ (R : Type u) [CommRing R] {X : TopCat.{w}} {ι : Type v} [LinearOrder ι]
    (U : OpenCover X ι), GoodCover U →
    ∃ K : CoverGrid (P := AbsolutePair X) U R, ∃ A : CC.{u,v,w} R,
    ∃ e : ∀ n, A.X n ≃ₗ[R] Nerve R (AbsolutePair X) U n,
    ∃ a : A ⟶ total K.grid,
      (∀ n x, e (n+1) (A.d n (n+1) x) = nerveD (P := AbsolutePair X) R U n (e n x)) ∧
      (∀ n, a.f n = ModuleCat.ofHom (nerveAugmentation R U n ∘ₗ (e n).toLinearMap) ≫
        (K.coords n 0).inv ≫ K.grid.ιTotal (up ℕ) n 0 n rfl) ∧
      QuasiIso a

end Geo0702.Augmentation.Spec
